module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Tests

/-! Readout links. At each marked occurrence a private truth table computes
a fixed local decoder. Checking the entire table costs a (very large) constant.
No bound on the efficiency of constructing this nonuniform verifier is asserted. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near
variable {E X Y I J : Type}

structure Row (X : Type) where
  addr : Fin 6 → X
  ok : Lab → Bool

def Row.eval (r : Row X) (a : X → Bool) := r.ok (a ∘ r.addr)

def Row.three (x y z : X) (f : Bool → Bool → Bool → Bool) : Row X :=
  ⟨fun i => if i = 0 then x else if i = 1 then y else z, fun b => f (b 0) (b 1) (b 2)⟩

@[simp] lemma Row.eval_three (x y z : X) (f : Bool → Bool → Bool → Bool) (a : X → Bool) :
    (three x y z f).eval a = f (a x) (a y) (a z) := rfl

def Row.same (x y : X) : Row X := .three x y y fun a b _ => decide (a = b)

@[simp] lemma Row.eval_same (x y : X) (a : X → Bool) :
    (same x y).eval a = true ↔ a x = a y := by simp [same]

def rowTest (r : E → Row X) : Test E X := ⟨fun e => (r e).addr, fun e => (r e).ok⟩

def rewire (T : Test E X) (f : X → Y) (e : E) : Row Y := ⟨f ∘ T.query e,T.accepts e⟩

lemma count_bad [Fintype E] {S : Finset I} {T : Test E X} {a : X → Bool}
    (f : I → E) (hf : Function.Injective f)
    (h : ∀ i ∈ S, T.accepts (f i) (response T a (f i)) ≠ true) :
    S.card ≤ verifierRejectionCount T a := by
  apply card_le_card_of_injOn f _ hf.injOn; intro i hi
  exact mem_filter.mpr ⟨mem_univ _,by simpa using h i hi⟩

/-- Each failure forces one rejected event in its own disjoint block. -/
lemma count_blocks [Fintype E] {S : Finset I} {T : Test E X} {a : X → Bool}
    (f : I × J → E) (hf : Function.Injective f)
    (h : ∀ i ∈ S, ¬∀ j, T.accepts (f (i,j)) (response T a (f (i,j))) = true) :
    S.card ≤ verifierRejectionCount T a := by
  classical
  push Not at h
  choose j hj using h
  let g : S → E := fun i => f (i.val,j i.val i.property)
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (congrArg Prod.fst (hf he))
  simpa using count_bad (T := T) (a := a) (S := univ) g hg (fun i _ => hj i.val i.property)

namespace Link
abbrev Table (I : Type) := (I → Bool) → Bool
abbrev Tape (I : Type) := I ⊕ (Table I × Table I) ⊕ Unit

def nand (f g : Table I) : Table I := fun z => !(f z && g z)

def row (v : View I X Bool) (embed : X → Y) (x : Y) (gate : Table I → Y) : Tape I → Row Y
  | .inl i => .same (gate (fun z => z i)) (embed (v.addr i))
  | .inr (.inl (f,g)) => .three (gate (nand f g)) (gate f) (gate g)
      fun a b c => decide (a = !(b && c))
  | .inr (.inr _) => .same x (gate v.act)

lemma complete (v : View I X Bool) (embed : X → Y) (x : Y) (gate : Table I → Y)
    (a : Y → Bool) (hg : ∀ f, a (gate f) = f ((a ∘ embed) ∘ v.addr))
    (hx : a x = v.get (a ∘ embed)) (t : Tape I) : (row v embed x gate t).eval a = true := by
  rcases t with i|⟨f,g⟩|u
  · simp [row,hg]
  · simp [row,hg,nand]
  · simp [row,hg,hx,View.get]

lemma sound [Fintype I] [Nonempty I] (v : View I X Bool) (embed : X → Y) (x : Y)
    (gate : Table I → Y) (a : Y → Bool) (h : ∀ t, (row v embed x gate t).eval a = true) :
    a x = v.get (a ∘ embed) := by
  let e := Fintype.equivFin I
  let z := (a ∘ embed) ∘ v.addr
  have ht := Compiler.complete (q := Fintype.card I) Fintype.card_pos
    (fun f => a (gate (fun b => f (b ∘ e.symm))) = f (z ∘ e.symm))
  have hin (i : Fin (Fintype.card I)) : a (gate (fun b => b (e.symm i))) = z (e.symm i) :=
    (Row.eval_same ..).mp (h (.inl (e.symm i)))
  have step (f g : Table I) (hf : a (gate f) = f z) (hg : a (gate g) = g z) :
      a (gate (nand f g)) = nand f g z := by
    have H := h (.inr (.inl (f,g)))
    simpa [row,hf,hg,nand] using H
  have hall := ht hin (fun _ _ hf hg => step _ _ hf hg) (fun b => v.act (b ∘ e))
  have he (b : I → Bool) : b ∘ e.symm ∘ e = b := by funext i; simp
  refine ((Row.eval_same ..).mp (h (.inr (.inr ())))).trans ?_
  simp only [Function.comp_assoc,he] at hall
  exact hall
end Link
end LPPCP.Near
