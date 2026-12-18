module

public import Lemmata.PerfectComm.Deterministic.Time.Words

@[expose] public section

/-! A deterministic program calculus for rational tables.

All instructions act on length-delimited words. There are no graph,
optimization, feasibility or sampling oracles. A program is finite and
is fixed across input sizes. The charge is deliberately conservative.
An elementary operation on packets of width b is charged (b+2)^16.
The width bounds *both* the cell count and the numerator and denominator
lengths, including those of the output. An iteration additionally pays
for the numerical value of its counter. A composition or a loop may
overpay for intermediate work. Its degree is fixed by the syntax.

The charged bit work is independent of Lean evaluation. The
reference semantics below gives a unique
output independently of the choice of resource certificates. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

inductive Op where
  | input | blank | lit (n : ℕ) | left | right | eq | le
  | add | neg | mul | inv | floor | half | digits | pow2
  | len | index | append | flatten | sorted | range | sum | wrap | tail

def Op.eval (o : Op) (w : Word) : Word :=
  let x := w.left
  let y := w.right
  match o with
  | .input => w
  | .blank => []
  | .lit n => enc n
  | .left => x
  | .right => y
  | .eq => enc (decide (x = y))
  | .le => enc (decide (x ≤ y))
  | .add => [x.head + y.head]
  | .neg => [-w.head]
  | .mul => [x.head * y.head]
  | .inv => [w.head⁻¹]
  | .floor => enc ⌊w.head⌋₊
  | .half => enc (⌊w.head⌋₊ / 2)
  | .digits => enc (Nat.log 2 ⌊w.head⌋₊ + 1)
  | .pow2 => enc (2^⌊w.head⌋₊ : ℕ)
  | .len => enc w.parse.length
  | .index => (x.parse[⌊y.head⌋₊]?).getD []
  | .append => x ++ y
  | .flatten => w.parse.flatten
  | .sorted => Word.table w.unpack
  | .range => enc (List.range ⌊w.head⌋₊)
  | .sum => [(w.parse.map Word.head).sum]
  | .wrap => 0 :: w
  | .tail => w.tail

inductive Prog where
  | atom (op : Op)
  | seq (p q : Prog)
  | pair (p q : Prog)
  | cond (test yes no : Prog)
  | each (body : Prog)
  | loop (body : Prog)

def repeatBody (f : Word → Word) (e x : Word) : ℕ → Word
  | 0 => x
  | i+1 => f (Word.pair e (Word.pair (enc i) (repeatBody f e x i)))

def Prog.eval : Prog → Word → Word
  | .atom op => op.eval
  | .seq p q => fun x => q.eval (p.eval x)
  | .pair p q => fun x => Word.pair (p.eval x) (q.eval x)
  | .cond p q r => fun x => if p.eval x = enc true then q.eval x else r.eval x
  | .each p => fun x => Word.frame (x.right.parse.map fun y => p.eval (Word.pair x.left y))
  | .loop p => fun x => repeatBody p.eval x.left x.right.right ⌊x.right.left.head⌋₊

def fee (b : ℕ) := (b+2)^16

theorem fee_ge (b : ℕ) : b+2 ≤ fee b :=
  (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))

/-- The two loop rules require a common body for all entries/iterations.
The packet and counter bounds are checked on actual, reached states. -/
inductive Run : Prog → Word → Word → ℕ → Prop where
  | atom {o : Op} {x : Word} {b t : ℕ} (source : Fits x b)
      (target : Fits (o.eval x) b) (cost : fee b ≤ t) : Run (.atom o) x (o.eval x) t
  | seq {p q : Prog} {x y z : Word} {a b t : ℕ}
      (first : Run p x y a) (next : Run q y z b) (cost : a+b+1 ≤ t) :
      Run (.seq p q) x z t
  | pair {p q : Prog} {x y z : Word} {a b t : ℕ}
      (left : Run p x y a) (right : Run q x z b) (cost : fee (a+b) ≤ t) :
      Run (.pair p q) x (Word.pair y z) t
  | cond {p q r : Prog} {x y : Word} {s : Bool} {a b t : ℕ}
      (test : Run p x (enc s) a) (branch : Run (if s then q else r) x y b) (cost : a+b+1 ≤ t) :
      Run (.cond p q r) x y t
  | each {p : Prog} {e : Word} {L : List Word} {f : Word → Word} {a b t : ℕ}
      (source : Fits (Word.pair e (Word.frame L)) a)
      (body : ∀ x ∈ L, Run p (Word.pair e x) (f x) b) (cost : fee (a+b) ≤ t) :
      Run (.each p) (Word.pair e (Word.frame L)) (Word.frame (L.map f)) t
  | loop {p : Prog} {e : Word} {f : ℕ → Word} {a b n t : ℕ}
      (source : Fits (Word.pair e (Word.pair (enc n) (f 0))) a)
      (body : ∀ i < n, Run p (Word.pair e (Word.pair (enc i) (f i))) (f (i+1)) b)
      (cost : fee (a+b+n) ≤ t) :
      Run (.loop p) (Word.pair e (Word.pair (enc n) (f 0))) (f n) t

namespace Run
variable {p : Prog} {x y : Word} {a b t : ℕ}

theorem mono (h : Run p x y a) (le : a ≤ t) : Run p x y t := by
  cases h with
  | atom src tgt cost => exact .atom src tgt (cost.trans le)
  | seq first next cost => exact .seq first next (cost.trans le)
  | pair l r cost => exact .pair l r (cost.trans le)
  | cond test branch cost => exact .cond test branch (cost.trans le)
  | each src body cost => exact .each src body (cost.trans le)
  | loop src body cost => exact .loop src body (cost.trans le)

theorem eval (h : Run p x y t) : p.eval x = y := by
  induction h with
  | atom => rfl
  | seq _ _ _ l r => exact congrArg _ l |>.trans r
  | pair _ _ _ l r => exact congrArg₂ Word.pair l r
  | @cond p q r x y s a b t _ _ _ test body =>
    simp only [Prog.eval,test]
    cases s <;> simpa using body
  | @each p e L f a b t _ _ _ ih =>
    simp only [Prog.eval,Word.left_pair,Word.right_pair,Word.parse_frame]
    exact congrArg Word.frame (List.map_congr_left ih)
  | @loop p e f a b n t _ _ _ ih =>
    simp only [Prog.eval,Word.left_pair,Word.right_pair,Codec.enc_nat,Word.head_one,Nat.floor_natCast]
    suffices ∀ i ≤ n, repeatBody p.eval e (f 0) i = f i from this n le_rfl
    intro i hi
    induction i with
    | zero => rfl
    | succ i prev => rw [repeatBody,prev (by omega),ih i hi]

theorem deterministic {z : Word} (h : Run p x y a) (g : Run p x z b) : y = z :=
  h.eval.symm.trans g.eval

theorem fits (h : Run p x y t) : Fits y t := by
  induction h with
  | @atom o x b t _ out cost =>
    exact out.mono (by have := fee_ge b; omega)
  | seq _ _ _ _ out => exact out.mono (by omega)
  | @pair p q x y z a b t _ _ cost l r =>
    exact (l.pair r).mono (by have := fee_ge (a+b); omega)
  | cond _ _ _ _ out => exact out.mono (by omega)
  | @each p e L f a b t src _ cost ih =>
    have size : L.length ≤ a := (Word.frame_ge L).trans src.split.2.1
    have le : (L.map f).length*(b+1) ≤ t := by
      rw [List.length_map]
      apply le_trans _ cost
      have h := Nat.mul_le_mul (show L.length ≤ a+b+2 by omega) (show b+1 ≤ a+b+2 by omega)
      exact h.trans ((sq _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    apply Fits.mono (a:=(L.map f).length*(b+1)) _ le
    apply Fits.frame
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ih x hx
  | @loop p e f a b n t src _ cost ih =>
    have := fee_ge (a+b+n)
    cases n with
    | zero => exact src.split.2.split.2.mono (by omega)
    | succ n => exact (ih n (by omega)).mono (by omega)

end Run
end Lemmata.PerfectComm.StabGen.Time
