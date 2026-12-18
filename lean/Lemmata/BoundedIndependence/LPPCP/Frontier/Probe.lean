module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Joint
public import Lemmata.BoundedIndependence.LPPCP.Quadratic

/-! Compile each readout once, with its own trace on the common variables.
Use as many complete copies as fit in a common polynomial tape budget.
The unused tail consists of passing equations. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
open Quadratic
variable {p b M K N h : ℕ} {W : Cube p → Prop} {V : Type}

abbrev Equation (V : Type) := LHS V × Bool

def loss (w : V → Bool) (e : Equation V) := val (e.2 ^^ e.1.value w)

def skipEq (V : Type) : Equation V := (.zero,false)

@[simp] lemma skip_loss (w : V → Bool) : loss w (skipEq V) = 0 := rfl

structure Probe (W : Cube p → Prop) (h N : ℕ) where
  V : Type
  [bits : Fintype V]
  pin : Fin p → V
  test : Fin p → Fin N → LHS V
  rhs : Fin p → Fin N → Bool
  positive : 0 < N
  yes : ∀ v, W v → ∃ w : V → Bool, w ∘ pin = v ∧ ∀ j, (∑ i, loss w (test j i,rhs j i)) = 0
  no : ∀ w : V → Bool, ∃ v, W v ∧ ∀ j, w (pin j) ≠ v j →
    (N:ℝ) ≤ h*∑ i, loss w (test j i,rhs j i)
attribute [instance] Probe.bits

namespace Lists
variable (L : Lists M p) (K : ℕ)
abbrev Var := Fin p ⊕ Fin M ⊕ (Σ j : Fin p, Fin (L.P j) ⊕ Fin (L.R j) × Fin K)

variable {K}

def cell (j : Fin p) (r : Fin (L.R j)) (i : Fin K) : Var L K := .inr (.inr ⟨j,.inr (r,i)⟩)

def input (j : Fin p) : Fin (M+M) → Var L K :=
  Fin.append (fun i : Fin M => .inr (.inl i)) (fun _ : Fin M => .inl j)

def address (j : Fin p) (r : Fin (L.R j)) (i : Fin K) : Wire (M+M) (L.P j) i.val → Var L K
  | .input t => L.input j t
  | .proof u => .inr (.inr ⟨j,.inl u⟩)
  | .gate k => L.cell j r ⟨k.val,k.isLt.trans i.isLt⟩

abbrev Programs (L : Lists M p) (K : ℕ) := (j : Fin p) → Fin (L.R j) → Circuit (M+M) (L.P j) K
variable (C : L.Programs K)

def lhs (j : Fin p) (r : Fin (L.R j)) : Option (Fin K) → LHS (Var L K)
  | none => .unary (L.cell j r (C j r).out)
  | some i => .quadratic (L.cell j r i) (L.address j r i ((C j r).left i)) (L.address j r i ((C j r).right i))

variable (w : Var L K → Bool)

def z : Cube M := fun i => w (.inr (.inl i))
def u : Cube p := w ∘ Sum.inl
def proof : L.Proofs := fun j i => w (.inr (.inr ⟨j,.inl i⟩))

lemma word (j : Fin p) : w ∘ L.input j = padded (L.z w) (L.u w j) := by
  funext i; refine Fin.addCases ?_ ?_ i <;> intro i <;>
    simp only [Function.comp_apply,input,padded,Fin.append_right,Fin.append_left] <;> rfl

lemma wire (j : Fin p) (r : Fin (L.R j)) (i : Fin K) (l : Wire (M+M) (L.P j) i.val) :
    w (L.address j r i l) = l.read (padded (L.z w) (L.u w j)) (L.proof w j)
      (fun a => w (L.cell j r ⟨a.val,a.isLt.trans i.isLt⟩)) := by
  cases l with
  | input t => exact congrFun (L.word w j) t
  | _ => rfl

lemma count (j : Fin p) (r : Fin (L.R j)) :
    (∑ i, loss w (L.lhs C j r i,true)) = (C j r).count (padded (L.z w) (L.u w j))
      (L.proof w j) (w ∘ L.cell j r) := by
  apply sum_congr rfl; rintro (_|i) _
  · simp [loss,lhs,LHS.value,Circuit.fail]
  · simp only [loss,lhs,LHS.value,L.wire,Circuit.fail,Circuit.next,Function.comp_apply]
    exact congrArg val ((show ∀ x y : Bool, (true ^^ (x ^^ y)) = (x ^^ !y) by decide) _ _)

abbrev Pack (N R K : ℕ) := ((Fin (N/R) × Fin R) ⊕ Fin (N%R)) × Option (Fin K)

def schedule (N R K : ℕ) : Fin (N*(K+1)) ≃ Pack N R K :=
  Fintype.equivOfCardEq (by simp [Pack]; rw [mul_comm (N/R),add_comm (R*(N/R)),Nat.mod_add_div])

def equations (j : Fin p) : Pack N (L.R j) K → Equation (Var L K)
  | (.inl (_,r),i) => (L.lhs C j r i,true)
  | (.inr _,_) => skipEq _

def tape (N : ℕ) (j : Fin p) (i : Fin (N*(K+1))) := L.equations C j (schedule N (L.R j) K i)

lemma total (N : ℕ) (j : Fin p) :
    (∑ i, loss w (L.tape C N j i)) = ((N/L.R j : ℕ):ℝ)*∑ r, (C j r).count
      (padded (L.z w) (L.u w j)) (L.proof w j) (w ∘ L.cell j r) := by
  rw [show (fun i => loss w (L.tape C N j i)) = (fun i => loss w (L.equations C j (schedule N (L.R j) K i))) from rfl,
    (schedule N (L.R j) K).sum_comp (fun i => loss w (L.equations C j i))]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,equations,skip_loss,sum_const_zero,
    add_zero, L.count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma bound (hN : ∀ j, L.P j + L.R j ≤ N) : Fintype.card (Var L K) ≤ p+(M+p*(N+N*K)) := by
  simp only [Var,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  have he : ∑ i, (L.P i+L.R i*K) ≤ ∑ _ : Fin p, (N+N*K) := by
    apply sum_le_sum; intro i _; have := hN i; gcongr <;> omega
  simpa using he

def honest (a : Cube M) (v : Cube p) (π : L.Proofs) : Var L K → Bool :=
  Sum.elim v (Sum.elim a (fun x => Sum.elim (π x.1) (fun u =>
    (C x.1 u.1).trace (padded a (v x.1)) (π x.1) u.2) x.2))

variable {C L} {D : Cube p → Cube M} {τ : ℝ}

def Joint.compile (hl : L.Joint W D τ) (hc : ∀ j r z π, (C j r).reject z π = (L.T j r).reject z π)
    (hn : 0 < N) (hs : ∀ j, L.P j + L.R j ≤ N) (hh : 2*((K:ℝ)+1) ≤ h*τ) :
    Probe W h (N*(K+1)) where
  V := Var L K
  pin := Sum.inl
  test j i := (L.tape C N j i).1
  rhs j i := (L.tape C N j i).2
  positive := by positivity
  yes := by
    intro v hv; obtain ⟨π,hπ⟩ := hl.1 v hv
    refine ⟨L.honest C (D v) v π,rfl,?_⟩
    intro j
    have he := hπ j; unfold err localRejection at he
    rw [div_eq_zero_iff] at he
    have hz := he.resolve_right (by have := L.pos j; positivity)
    rw [L.total]
    change ((N/L.R j : ℕ):ℝ) * (∑ r, (C j r).count (padded (D v) (v j)) (π j)
      ((C j r).trace (padded (D v) (v j)) (π j))) = 0
    simp only [Circuit.honest,hc,hz,mul_zero]
  no := by
    intro w; obtain ⟨v,hv,he⟩ := hl.2 (L.z w) (L.u w) (L.proof w)
    refine ⟨v,hv,?_⟩
    intro j hj
    have ht := he j
    have hv' : val (L.u w j ^^ v j) = 1 := by
      change L.u w j ≠ v j at hj; revert hj; cases L.u w j <;> cases v j <;> simp [val]
    have hr := L.pos j; rw [hv',mul_one,err,localRejection,le_div_iff₀ (by positivity)] at ht
    have he' : τ * L.R j ≤ ∑ r, (C j r).count (padded (L.z w) (L.u w j))
        (L.proof w j) (w ∘ L.cell j r) := ht.trans (sum_le_sum (fun r _ => by
      rw [← hc]; exact Circuit.sound _ _ _ (w ∘ L.cell j r)))
    have hn' : N ≤ 2*(N/L.R j)*L.R j := by
      have hd := Nat.div_add_mod N (L.R j); have hm := Nat.mod_lt N hr
      have hp := Nat.le_mul_of_pos_right (L.R j) (Nat.div_pos (by have := hs j; omega) hr : 0 < N/L.R j)
      rw [mul_assoc,mul_comm (N/L.R j)]; omega
    have hb : (N:ℝ) ≤ 2*((N/L.R j:ℕ):ℝ)*L.R j := by exact_mod_cast hn'
    rw [L.total]; push_cast
    exact le_trans (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (K:ℝ)+1)) (by
      linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((N/L.R j:ℕ):ℝ)*L.R j),
        mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (h:ℝ)*((N/L.R j:ℕ):ℝ))])
end Lists
end LPPCP.Frontier
