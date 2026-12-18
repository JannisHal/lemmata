module

public import Lemmata.PerfectComm.Deterministic.Time.Frames

@[expose] public section

/-! Generating the command list and operating on the stack. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open Lemmata.PerfectComm Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
  {U V X Y Z D : ∀ i, Finset (α i)} {L : ∀ i, Finset (Finset (α i))}
  {v₁ v₂ v₃ : ∀ i, α i} {μ ν : ∀ i, α i → ℝ} {r z : I → ℝ} {e : I → Bool}

variable {m d : I → ℕ} {S : ∀ i, List (β i)} {Z₀ : ∀ i, State (α i)}

theorem Known.headD (h : Known s S) (z : Known s v) :
    Known s (fun i => (S i).headD (v i)) := by
  apply Known.cond (h.eq (Known.nil s β))
  · intro J t f r e
    exact (z.pull r).congr (fun j => by simp [e j])
  · intro J t f r e
    have H := (h.pull r).congr (fun j => (List.cons_head_tail (e j)).symm)
    have K : Known t (fun j => (S (f j)).head (e j)) :=
      Seen.left (y:=fun j => enc (S (f j)).tail) H.seen
    exact K.congr (fun j => congrArg (fun l => l.headD (v (f j))) (List.cons_head_tail (e j)))

theorem Known.tail (h : Known s S) : Known s (fun i => (S i).tail) := by
  apply Known.cond (h.eq (Known.nil s β))
  · intro J t f r e
    exact (Known.nil t _).congr (fun j => by simp [e j])
  · intro J t f r e
    have H := (h.pull r).congr (fun j => (List.cons_head_tail (e j)).symm)
    exact Seen.right (x:=fun j => enc ((S (f j)).head (e j))) H.seen

theorem Known.saved (h : Known s Z₀) : Known s (fun i => Time.saved (Z₀ i)) :=
  h.snd.snd.headD ((Known.empty s α).pair (h.fst.pair (Known.nil _ _)))

theorem Known.enter (k : Known s V) (h : Known s Z₀) :
    Known s (fun i => Time.enter (V i) (Z₀ i)) :=
  h.fst.pair ((Known.nil _ _).pair ((k.pair (h.fst.pair (Known.nil _ _))).cons h.snd.snd))

theorem Known.middle (h : Known s Z₀) (n : Known s a) (time : Small s a)
    (pow : Small s (fun i => 2^(a i))) :
    Known s (fun i => Time.middle (a i) (Z₀ i)) := by
  have K := h.saved
  have D := K.snd.fst.damp h.snd.fst ((Known.nat _ 4).nmul (n.npow2 time))
    ((Small.const s 4).mul pow)
  exact D.pair ((Known.nil _ _).pair ((K.fst.pair (K.snd.fst.pair h.snd.fst)).cons h.snd.snd.tail))

theorem Known.unitWeight (h : Known s μ) (k : Known s V) :
    Known s (fun i => StabGen.unit (μ i) (V i)) := by
  apply h.domain.tabulate
  intro J t f r x m
  exact Known.ite (m.mem (k.pull r)) (((h.pull r).lookup m).div ((h.mass k).pull r)) (Known.zero _)

theorem Known.init (k : Known s (fun i => (univ : Finset (α i)))) :
    Known s (fun i => Time.init (α i)) :=
  (k.constant (Known.one _)).pair ((Known.nil _ _).pair (Known.nil _ _))

theorem Known.script (kd : Known s d) (td : Small s d) (factor : Small s (fun i => 2^(d i))) :
    Known s (fun i => Time.script (d i)) := by
  have z := Known.nat s 0
  apply Known.iterate (fun _ => Time.script) kd td (z.pair z).singletonList
  · have one := Small.const s 1
    have four := Small.const s 4
    obtain ⟨b,hb⟩ := (four.mul factor).mul (((four.add (td.add one)).add one).add one)
    refine ⟨b,fun i k hk => ?_⟩
    apply Fits.mono _ (hb i)
    have len : (Time.script k).length ≤ 4*2^(d i) :=
      (Nat.le_add_right _ 3).trans ((script_length k).le.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk.le)))
    apply Fits.mono _ (Nat.mul_le_mul_right _ len)
    apply Size.list
    intro x hx
    have h := command_le hx
    exact Size.pair (Size.nat (Nat.lt_succ_of_le h.1)) (Size.nat (h.2.trans_lt (by omega)))
  · intro J t f r j k _ prev
    have enter := (Known.nat t 1).pair (Known.nat t 0)
    have mid := (Known.nat t 2).pair k
    have leave := (Known.nat t 3).pair k
    exact enter.cons (prev.append (mid.cons (prev.append leave.singletonList)))

theorem Clock.script (c : Clock s α m d) : Known s (fun i => Time.script (d i)) :=
  c.kd.script c.td c.factor

end Lemmata.PerfectComm.StabGen.Time
