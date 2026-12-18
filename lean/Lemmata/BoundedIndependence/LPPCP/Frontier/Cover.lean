module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Readout
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Code
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Seed

/-! Existential circuits in local (gate-and-wire) form. The output is the
conjunction of bounded truth tables; all wires except the pins are hidden.
A conventional NAND circuit is included by guessing its entire trace. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
open Near
variable {p b k M : ℕ}

structure Cover (p : ℕ) where
  X : Type
  E : Type
  [bits : Fintype X]
  [events : Fintype E]
  pin : Fin p → X
  row : E → Row X
attribute [instance] Cover.bits Cover.events

namespace Cover
variable (C : Cover p)

def word (x : C.X → Bool) : Cube p := x ∘ C.pin

def accepts (v : Cube p) := ∃ x, (∀ e, (C.row e).eval x = true) ∧ C.word x = v

def Small (b : ℕ) := p ≤ b ∧ Fintype.card C.X ≤ b ∧ Fintype.card C.E ≤ b

def ofNand {w : ℕ} (T : Circuit p w k) : Cover p where
  X := Gates.Addr p w k
  E := Option (Fin k)
  pin := Sum.inl
  row i := Gates.row T (.inl i)

theorem nand {w : ℕ} (T : Circuit p w k) :
    (ofNand T).Small (p+w+k+1) ∧ ∀ z, (ofNand T).accepts z ↔ ∃ u, T.reject z u = false := by
  refine ⟨?_,?_⟩
  · change p ≤ _ ∧ Fintype.card (Gates.Addr p w k) ≤ _ ∧ Fintype.card (Option (Fin k)) ≤ _
    simp only [Gates.Addr,Fintype.card_sum,Fintype.card_fin,Fintype.card_option]; omega
  intro z; constructor
  · rintro ⟨x,hx,rfl⟩
    let v := (ofNand T).word x
    let u : Cube w := fun i => x (.inr (.inl i))
    let t : Cube k := fun i => x (.inr (.inr i))
    have hp : Gates.pack v u t = x := by funext i; rcases i with _|_|_ <;> rfl
    have he (i) := (Gates.test_iff T v u t i).mp (by rw [hp]; exact hx i)
    have hh := he none; rw [T.trace_unique v u t (fun i => he (some i))] at hh
    exact ⟨u,hh⟩
  · rintro ⟨u,hu⟩; refine ⟨Gates.pack z u (T.trace z u),?_,rfl⟩
    intro i; apply (Gates.test_iff ..).mpr
    cases i with
    | none => exact hu
    | some i => rw [Circuit.fail,Circuit.trace,Bool.xor_self]

/-- The extra message digits are always zero. -/
def fill (k : ℕ) (v : Cube p) : Cube k := fun i => if h : i.val < p then v ⟨i.val,h⟩ else false

lemma inject (hk : p ≤ k) : Function.Injective (fill (p := p) k) := by
  intro x y he; funext i
  simpa [fill,i.isLt] using congrFun he ⟨i.val,i.isLt.trans_le hk⟩

variable (A : System k M)
abbrev Addr (C : Cover p) (k M : ℕ) := C.X ⊕ Fin M × Fin (k+1)
abbrev Check (C : Cover p) (k M : ℕ) := C.E ⊕ Fin M × Option (Fin k)

def acc (r : Fin M) (i : Fin (k+1)) : Addr C k M := .inr (r,i)

def test : Check C k M → Row (Addr C k M)
  | .inl e => ⟨Sum.inl ∘ (C.row e).addr,(C.row e).ok⟩
  | .inr (r,none) => .three (C.acc r 0) (C.acc r 0) (C.acc r 0) (fun u _ _ => !u)
  | .inr (r,some i) =>
    if h : i.val < p then .three (.inl (C.pin ⟨i.val,h⟩)) (C.acc r i.castSucc) (C.acc r i.succ)
      (fun z u v => decide (v = if i ∈ A r then z ^^ u else u))
    else .same (C.acc r i.succ) (C.acc r i.castSucc)

def lift (x : C.X → Bool) : Addr C k M → Bool := Sum.elim x (fun ri =>
  parity (Seed.takeMask (A ri.1) ri.2) (fill k (C.word x)))

lemma step (a : Addr C k M → Bool) (r : Fin M) (i : Fin k) :
    (C.test A (.inr (r,some i))).eval a = true ↔ a (C.acc r i.succ) =
      if i ∈ A r then fill k (C.word (a ∘ Sum.inl)) i ^^ a (C.acc r i.castSucc) else a (C.acc r i.castSucc) := by
  by_cases h : i.val < p <;> simp [test,h,fill,word]

lemma correct (a : Addr C k M → Bool) : (∀ e, (C.test A e).eval a = true) ↔
    (∀ e, (C.row e).eval (a ∘ Sum.inl) = true) ∧ C.lift A (a ∘ Sum.inl) = a := by
  constructor
  · intro h; refine ⟨fun e => h (.inl e),?_⟩
    funext x; rcases x with x|⟨r,i⟩
    · rfl
    change parity (Seed.takeMask (A r) i) (fill k (C.word (a ∘ Sum.inl))) = a (C.acc r i)
    induction i using Fin.induction with
    | zero => symm; simpa [test] using h (.inr (r,none))
    | succ i ih => rw [Seed.update,ih]; exact ((C.step A a r i).mp (h _)).symm
  · rintro ⟨h,hh⟩ e; rcases e with e|⟨r,_|i⟩
    · exact h e
    · rw [← hh]; simp [test,lift,acc]
    · rw [← hh]; apply (C.step ..).mpr; simp [lift,acc,Seed.update]

def read (j : Fin p) : Fin (M+M) → Addr C k M :=
  Fin.append (fun r : Fin M => C.acc r (Fin.last k)) (fun _ : Fin M => .inl (C.pin j))

lemma read_lift (j : Fin p) (x : C.X → Bool) : C.lift A x ∘ C.read j =
    padded (eval A (fill k (C.word x))) (C.word x j) := by
  funext i; refine Fin.addCases ?_ ?_ i
  · intro r; simp [read,padded,lift,acc,eval]
  · intro r; simp only [Function.comp_apply,read,padded,Fin.append_right]; rfl

abbrev count (C : Cover p) (k M : ℕ) := Fintype.card (Check C k M) + 1
abbrev Events (C : Cover p) (k M : ℕ) := Check C k M ⊕ Tags (M+M) (C.count k M)

def checks (j : Fin p) : Events C k M → Row (Addr C k M)
  | .inl e => C.test A e
  | .inr i => ⟨fun _ => C.read j i.1,fun _ => true⟩

def presentation (hm : 0 < M) (j : Fin p) : Marked (M+M) where
  X := Addr C k M
  E := Events C k M
  T := rowTest (C.checks A j)
  pin := C.read j
  k := C.count k M
  pos := Nat.succ_pos _
  tag := ⟨Sum.inr,Sum.inr_injective⟩
  marked _ := rfl
  density := by
    simp only [Events,Tags,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := Nat.le_mul_of_pos_left (C.count k M) (by omega : 0 < M+M)
    unfold count at *; simp only [Check,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at *; omega

lemma language (hm : 0 < M) (j : Fin p) : (C.presentation A hm j).Describes
    (fun z => ∃ v, C.accepts v ∧ padded (eval A (fill k v)) (v j) = z) := by
  intro z; constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨C.lift A x,?_,C.read_lift A j x⟩
    change ∀ e, (C.checks A j e).eval _ = true
    rintro (e|i)
    · exact (C.correct A (C.lift A x)).mpr ⟨hx,rfl⟩ e
    · rfl
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨h,he⟩ := (C.correct A a).mp (fun e => ha (.inl e))
    refine ⟨_,⟨_,h,rfl⟩,?_⟩
    rw [← C.read_lift A j,he]; rfl

/-- A monotone expression with no hidden dependence on the circuit. -/
def room (b k M : ℕ) := 2*((b+M*(k+1))+(M+M)*(b+M*(k+1)+1)+(b+M*(k+1)))

lemma size (hm : 0 < M) (j : Fin p) (hb : C.Small b) : 2*(C.presentation A hm j).size ≤ room b k M := by
  change 2*(Fintype.card (Events C k M) + Fintype.card (Addr C k M)) ≤ _
  simp only [room,Events,Tags,Addr,count,Check,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_option]
  have := hb.2.1; have := hb.2.2; gcongr
end Cover
end LPPCP.Frontier
