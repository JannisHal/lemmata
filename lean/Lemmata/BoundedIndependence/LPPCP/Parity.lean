module

public import Lemmata.BoundedIndependence.LPPCP.Coset

/-! Corollary 9, parity step. The rank cost is linear in the total support size,
not exponential in the width of the parities. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {X Y : Type} {m M : ℕ} {u : X → Cube m} {v : Y → Cube m}

lemma mismatch (a : X → Bool) (b : Y → Bool) :
    RankLE (fun x y => val (a x ^^ b y)) 2 := by
  have h := (RankLE.one (fun x => val (a x)) (fun y => val (!(b y)))
      (fun _ => val_nn _) (fun _ => val_nn _)).add
    (RankLE.one (fun x => val (!(a x))) (fun y => val (b y)) (fun _ => val_nn _) (fun _ => val_nn _))
  convert h using 1
  funext x y; cases a x <;> cases b y <;> norm_num [val]

def parityLoss (S : Mask m) (e : Cube m) := (∑ i ∈ S, val (e i)) - val (parity S e)

/-- The extra loss when the next bit is processed is twice the product of that
mismatch and the previous parity mismatch. The order can be chosen arbitrarily. -/
lemma parityLoss_insert {i : Fin m} {S : Mask m} (hi : i ∉ S) (e : Cube m) :
    parityLoss (insert i S) e = parityLoss S e + 2 * (val (e i) * val (parity S e)) := by
  unfold parityLoss; rw [sum_insert hi, parity_insert hi]
  cases e i <;> cases parity S e <;> norm_num [val]; ring

lemma parityLoss_rank (u : X → Cube m) (v : Y → Cube m) (S : Mask m) :
    RankLE (fun x y => parityLoss S (xor (u x) (v y))) (4*S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, by simp, ⟨⟨Empty.elim, Empty.elim, ?_, ?_, by simp [parityLoss, val]⟩⟩⟩ <;>
      intro i <;> cases i
  | @insert i S hi ih =>
    have hp := mismatch (fun x => parity S (u x)) (fun y => parity S (v y))
    have hb := mismatch (fun x => u x i) (fun y => v y i)
    simp_rw [parityLoss_insert hi, parity_xor, card_insert_of_notMem hi, Nat.mul_add, Nat.mul_one]
    exact ih.add ((hb.mul hp).scale (by norm_num : (0:ℝ) ≤ 2))

def density (B : System m M) (i : Fin m) : ℝ :=
  (M:ℝ)⁻¹ * ∑ j, if i ∈ B j then (1:ℝ) else 0

def residual (B : System m M) (α : ℝ) (e : Cube m) :=
  (∑ i, (α / m - density B i) * val (e i)) + (M:ℝ)⁻¹ * ∑ j, parityLoss (B j) e

def cost (B : System m M) : ℕ := 2*m + 4*(∑ j, (B j).card)

lemma residual_rank {B : System m M} {α : ℝ} (hd : ∀ i, density B i ≤ α / m)
    (u : X → Cube m) (v : Y → Cube m) :
    RankLE (fun x y => residual B α (xor (u x) (v y))) (cost B) := by
  have h₁ := RankLE.sum univ (fun i x y => (α / m - density B i) * val (u x i ^^ v y i))
    (fun _ => 2) fun i _ => (mismatch _ _).scale (sub_nonneg.mpr (hd i))
  have h₂ := RankLE.sum univ (fun j x y => parityLoss (B j) (xor (u x) (v y)))
    (fun j => 4*(B j).card) fun j _ => parityLoss_rank u v _
  have h := h₁.add (h₂.scale (by positivity : 0 ≤ (M:ℝ)⁻¹))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at h
  rw [Nat.mul_comm m] at h
  exact h

lemma cost_le (B : System m M) : cost B ≤ 2*m + 4*(M*m) := by
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa using sum_le_card_nsmul univ (fun j => (B j).card) m (fun j _ => by simpa using card_le_univ (B j))

lemma residual_eq (B : System m M) (α : ℝ) (e : Cube m) :
    residual B α e = α * (wt e / m) - wt (eval B e) / M := by
  have hd : (∑ i, density B i * val (e i)) = (M:ℝ)⁻¹ * ∑ j, ∑ i ∈ B j, val (e i) := by
    simp only [density, mul_assoc, sum_mul, ← mul_sum]
    congr 1; rw [sum_comm]
    exact sum_congr rfl fun j _ => by simp [ite_mul]
  simp only [residual, parityLoss, sub_mul, sum_sub_distrib, hd, ← mul_sum, wt, eval]
  ring

/-- Deterministic promises required of the parity sampler. -/
structure Sampler (B : System m M) (δ α s : ℝ) : Prop where
  sparse : ∀ i, density B i ≤ α / m
  spread : ∀ e : Cube m, δ ≤ wt e / m → s ≤ wt (eval B e) / M

lemma Sampler.sound {B : System m M} {δ α s : ℝ} (hB : Sampler B δ α s)
    (h : ∀ x y, δ ≤ dist (u x) (v y) / m) (x : X) (y : Y) :
    s ≤ dist (eval B (u x)) (eval B (v y)) / M := by
  rw [dist_wt, ← eval_xor]; exact hB.spread _ (h x y)

lemma parity_identity (B : System m M) (α η : ℝ) (x y : Cube m) :
    α * (dist x y / m - η) = (dist (eval B x) (eval B y) / M - α*η) +
      residual B α (xor x y) := by
  rw [residual_eq, eval_xor, dist_wt, dist_wt]; ring

theorem parity_transfer {B : System m M} {α η R : ℝ} (hα : 0 < α)
    (hd : ∀ i, density B i ≤ α/m) (hr : RankLB (slack u v η) R) :
    RankLB (slack (eval B ∘ u) (eval B ∘ v) (α*η)) (R - cost B) :=
  transfer id hα (by norm_num : (0:ℝ) ≤ 1)
    (fun x y => by rw [one_mul]; exact parity_identity B α η (u x) (v y)) (residual_rank hd u v) hr

/-- The parity thresholds leave a positive gap depending on ρ only. -/
lemma parity_gap {ρ δ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) (hδ : 0 < δ) :
    let γ := (1-ρ)/8
    let α := (1+γ)*γ/δ
    let c := α*(ρ*δ)
    let s := γ-2*γ^2
    0 < α ∧ 0 < c ∧ s-c = 5*γ^2 + 8*γ^3 ∧ c < s ∧ s < 1 := by
  intro γ α c s
  have hγ : 0 < γ := by unfold γ; linarith
  have hγ' : γ < 1 := by unfold γ; linarith
  have hp : 0 < α := by unfold α; positivity
  have he : s-c = 5*γ^2 + 8*γ^3 := by unfold s c α γ; field_simp; ring
  refine ⟨hp, mul_pos hp (by positivity), he, sub_pos.mp ?_, ?_⟩
  · rw [he]; positivity
  · unfold s; nlinarith
end LPPCP
