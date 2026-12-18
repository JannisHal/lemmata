module

public import Lemmata.BoundedIndependence.LPPCP.Circuit

/-! Explicit fixed-incidence CSP syntax for the target of the amplifier. Bits are
F₂ elements, with `^^` as addition and `&&` as multiplication. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

namespace LPPCP.Quadratic
variable {M p K R a d : ℕ} {V : Type}

abbrev Var (M p K R : ℕ) := Fin M ⊕ Fin p ⊕ (Fin R × Fin K)

lemma variable_count (M p K R : ℕ) : Fintype.card (Var M p K R) = M+p+R*K := by
  simp [Var,add_assoc]

/-- The gate traces are *unconstrained* variables, not an honest-trace promise. -/
def assignment : Assignment M p K R ≃ (Var M p K R → Bool) where
  toFun w := Sum.elim w.z (Sum.elim w.proof (fun j => w.tr j.1 j.2))
  invFun x := ⟨fun i => x (.inl i), fun i => x (.inr (.inl i)), fun r i => x (.inr (.inr (r,i)))⟩
  left_inv _ := rfl
  right_inv x := by funext v; rcases v with i|i|⟨r,i⟩ <;> rfl

/-- The three allowed left sides are 0, x, and w + u*v. -/
inductive LHS (V : Type) where
  | zero
  | unary (x : V)
  | quadratic (w u v : V)

def LHS.value (x : V → Bool) : LHS V → Bool
  | .zero => false
  | .unary i => x i
  | .quadratic w u v => x w ^^ (x u && x v)

def LHS.support [DecidableEq V] : LHS V → Finset V
  | .zero => ∅
  | .unary i => {i}
  | .quadratic w u v => {w,u,v}

lemma arity [DecidableEq V] (f : LHS V) : f.support.card ≤ 3 := by
  cases f with
  | zero | unary => simp [LHS.support]
  | quadratic w u v =>
    exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
      ((Finset.card_insert_le ..).trans (by simp)))

variable (C : Tests M p K R)

def location (r : Fin R) (i : Fin K) : Wire M p i.val → Var M p K R
  | .input j => .inl j
  | .proof j => .inr (.inl j)
  | .gate j => .inr (.inr (r,⟨j.val,j.isLt.trans i.isLt⟩))

lemma read_location (r : Fin R) (i : Fin K) (l : Wire M p i.val) (w : Assignment M p K R) :
    assignment w (location r i l) = l.read w.z w.proof (fun j => w.tr r ⟨j.val,j.isLt.trans i.isLt⟩) := by
  cases l <;> rfl

/-- No right-hand-side word is an argument of `lhs`. -/
def lhs : Checks M K R a d → LHS (Var M p K R)
  | (.inl _, i, _, none) => .unary (.inl i)
  | (.inl _, _, _, some _) => .zero
  | (.inr _, _, r, none) => .unary (.inr (.inr (r,(C r).out)))
  | (.inr _, _, r, some i) => .quadratic (.inr (.inr (r,i)))
      (location r i ((C r).left i)) (location r i ((C r).right i))

def target (b : Cube M) : Checks M K R a d → Bool
  | (.inl _, i, _, none) => b i
  | (.inl _, _, _, some _) => false
  | (.inr _, _, _, _) => true

lemma unary_changes (b b' : Cube M) (j : Checks M K R a d) (hj : target b j ≠ target b' j) :
    ∃ i : Fin M, lhs C j = .unary (.inl i) ∧ target b j = b i ∧ target b' j = b' i := by
  rcases j with ⟨_|_,i,r,_|k⟩ <;> simp [target] at hj
  exact ⟨i,rfl,rfl,rfl⟩

/-- Exact evaluation on *every* assignment and check, including the tautological
padding. Together with `checks_card` this identifies the unweighted system. -/
theorem failure_eq (b : Cube M) (w : Assignment M p K R) (j : Checks M K R a d) :
    failure C b w j = (target b j ^^ (lhs C j).value (assignment w)) := by
  rcases j with ⟨_|_,i,r,_|k⟩
  · rfl
  · rfl
  · exact (show ∀ x : Bool, (!x) = (true ^^ x) by decide) (w.tr r (C r).out)
  · simp only [failure,Circuit.fail,Circuit.next,target,lhs,LHS.value,read_location]
    exact (show ∀ x y : Bool, (x ^^ !y) = (true ^^ (x ^^ y)) by decide) _ _
end LPPCP.Quadratic
