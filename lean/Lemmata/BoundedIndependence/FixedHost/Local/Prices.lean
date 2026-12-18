module

public import Lemmata.BoundedIndependence.FixedHost.Local.Additive
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
An edge price can read any k coordinates of the input. The coordinates
may differ from edge to edge. We sum the drift only over the chosen tour.
-/
variable {I V : Type} [DecidableEq I] [Fintype I] [Fintype V] {k : ℕ}

def LocalPrices (k : ℕ) (D : Cube I → Pricing V) : Prop :=
  ∀ a b, ∃ U : Finset I, U.card ≤ k ∧ Reads U (fun x => (D x).cheap a b)

def payment (D : Cube I → Pricing V) (C : Circuit V) (a b : V) (x : Cube I) : ℝ :=
  (if (D x).cheap a b then 1 else 2) * (C.w a b : ℝ)

variable {D : Cube I → Pricing V}

omit [Fintype I] [DecidableEq I] in
lemma total_payment (C : Circuit V) (x : Cube I) :
    (C.twiceCost (D x) : ℝ) = ∑ a, ∑ b, payment D C a b x := by
  simp only [Circuit.twiceCost,payment,Nat.cast_sum,Nat.cast_mul,apply_ite Nat.cast,
    Nat.cast_one, Nat.cast_ofNat]

omit [Fintype I] [DecidableEq I] in
lemma max_payment (P : Pricing V) (C : Circuit V) :
    (C.twiceCost P : ℝ) ≤ 4 * Fintype.card V := by
  have hh : C.twiceCost P ≤ 4 * Fintype.card V := by
    rw [C.payment]
    have h : (∑ a, (C.retain P).loss a) ≤ 2 * Fintype.card V := by
      simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using
        sum_le_sum (s := (univ : Finset V)) (fun a _ =>
          show (C.retain P).loss a ≤ 2 from Nat.sub_le 2 _)
    omega
  exact_mod_cast hh

lemma LocalPrices.edge (h : LocalPrices k D) (C : Circuit V) (a b : V) :
    Budget k (C.w a b) (payment D C a b) := by
  obtain ⟨U,hU,hr⟩ := h a b
  apply Budget.one _ hU (by positivity)
  · intro x z
    unfold payment
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (C.w a b)]
  · intro x z he
    unfold payment
    rw [show (D x).cheap a b = (D z).cheap a b from hr x z he]

lemma LocalPrices.total (h : LocalPrices k D) (C : Circuit V) :
    Budget k (2*Fintype.card V) (fun x => C.twiceCost (D x)) := by
  have hw : (∑ a, ∑ b, (C.w a b : ℝ)) = 2*Fintype.card V := by
    simp only [← Nat.cast_sum,C.full,sum_const,card_univ,smul_eq_mul]
    push_cast
    ring
  simp only [total_payment]
  rw [← hw]
  exact Budget.add univ _ _ fun a _ =>
    Budget.add univ (payment D C a) _ fun b _ => h.edge C a b

variable {N : ℕ} {P : Cube I → Pricing (Fin N)}

def slack (P : Cube I → Pricing (Fin N)) (β : ℝ) (C : Circuit (Fin N)) (x : Cube I) : ℝ :=
  (2*(N:ℝ))⁻¹ * C.twiceCost (P x) - β

lemma LocalPrices.slack_budget (h : LocalPrices k P) (hN : 0 < N)
    (β : ℝ) (C : Circuit (Fin N)) : Budget k 1 (slack P β C) := by
  have he := (h.total C).unit (a := (2*(N:ℝ))⁻¹) (b := β) (by positivity)
  rwa [Fintype.card_fin,inv_mul_cancel₀ (by positivity : 2*(N:ℝ) ≠ 0)] at he

omit [Fintype I] [DecidableEq I] in
lemma slack_le {β γ : ℝ} (hN : 0 < N) (C : Circuit (Fin N)) (x : Cube I)
    (h : (C.twiceCost (P x) : ℝ) ≤ 2*N*γ) : slack P β C x ≤ γ - β := by
  exact sub_le_sub ((inv_mul_le_iff₀ (by positivity : 0 < 2*(N:ℝ))).mpr h) le_rfl

omit [Fintype I] [DecidableEq I] in
lemma slack_max {β : ℝ} (hN : 0 < N) (hb : 1 ≤ β) (C : Circuit (Fin N)) (x : Cube I) :
    slack P β C x ≤ 1 := by
  refine le_trans (slack_le hN C x (γ := 2) ?_) (by linarith)
  simpa only [Fintype.card_fin] using (max_payment (P x) C).trans
    (by rw [Fintype.card_fin]; linarith : 4*(Fintype.card (Fin N):ℝ) ≤ 2*N*2)

end FixedHost.Rank.Local
