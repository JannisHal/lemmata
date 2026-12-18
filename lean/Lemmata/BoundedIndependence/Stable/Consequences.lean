module

public import Lemmata.BoundedIndependence.Stable.Explicit
public import Lemmata.BoundedIndependence.Stable.Knapsack
public import Lemmata.XCLowerBounds.Defs
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Simultaneous exact consequences on one recursively specified sequence. -/
noncomputable section
open Finset Lemmata.ExtendedFormulations Lemmata.XCLowerBounds
open scoped Classical
namespace Stable
variable {N : ℕ}

theorem exact_lift (G : SimpleGraph (Fin N)) : sdpRank (table G 1) ≤ xcPSD (stabPolytope G) := by
  let v (s : Sol G) := incidence s.val
  let h (W : Finset (Fin N)) : (Fin N → ℝ) →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ (independentSetOpt G W) -
      (∑ i ∈ W, (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  have hv (s : Sol G) : v s ∈ stabPolytope G := subset_convexHull ℝ _
    ⟨s.val,G.isIndepSet_iff.mpr (fun _ hx _ hy _ => s.property _ hx _ hy),rfl⟩
  have he (W) (s : Sol G) : h W (v s) = table G 1 W s := by
    change independentSetOpt G W - (∑ i ∈ W, (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ)) (v s) = _
    simp [LinearMap.sum_apply,v,incidence,table,value,inter_comm W]
  have hh (W) : ∀ z ∈ stabPolytope G, 0 ≤ h W z := by
    suffices stabPolytope G ⊆ (h W) ⁻¹' Set.Ici 0 from fun _ hz => this hz
    refine convexHull_min ?_ (Convex.affine_preimage _ (convex_Ici _))
    rintro _ ⟨S,hS,rfl⟩
    let s : Sol G := ⟨S,fun _ hx _ hy ha => G.isIndepSet_iff.mp hS hx hy ha.ne ha⟩
    change 0 ≤ h W (v s)
    rw [he,table,one_mul]
    exact sub_nonneg.mpr (le_independentSetOpt _ _ _)
  have eq : table G 1 = slackMatrix h v := by ext W s; exact (he W s).symm
  rw [eq]; exact Proof.sdpRank_slackMatrix_le_xcPSD _ _ hv hh

def Consequences (G : SimpleGraph (Fin N)) (D : ℕ) (c : ℝ) : Prop :=
  Bounded G D ∧ Fintype.card (Edge G) ≤ N*D ∧
  (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ xcPSD (stabPolytope G) ∧
  (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ xc (stabPolytope G) ∧
  (∀ ℓ, (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcIndependentSet (Odd.graph G ℓ) 1 ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcSD (Odd.graph G ℓ) 1) ∧
  N ≤ Fintype.card (Bag.Item G) ∧ Fintype.card (Bag.Item G) ≤ (2+D)*N ∧
  (∀ i, 0 < Bag.size G i) ∧
  (⌈Real.exp (c/(2+D) * Fintype.card (Bag.Item G))⌉₊ : ℕ∞) ≤ xcPSD (knapsack (Bag.size G) (Bag.cap G)) ∧
  (⌈Real.exp (c/(2+D) * Fintype.card (Bag.Item G))⌉₊ : ℕ∞) ≤ xc (knapsack (Bag.size G) (Bag.cap G))

theorem simultaneous : ∃ (k D : ℕ) (R : Tanner.Recipe k) (c : ℝ), 0 < c ∧
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → Nonempty (R.Labels N) ∧ ∀ H : R.Labels N,
      Consequences H.graph D c := by
  obtain ⟨k,R,c,hc,N₀,h⟩ := Tanner.explicit 1 le_rfl
  let D := k*6*(6*k)*2^(k*6)
  refine ⟨k,D,R,c,hc,N₀,fun N hN => ⟨(h N hN).1,fun H => ?_⟩⟩
  obtain ⟨hb,hr,hs,hl⟩ := (h N hN).2 H
  let G := H.graph
  have hm : Fintype.card (Edge G) ≤ N*D := sparse G hb
  have he : Fintype.card (Bag.Item G) = N+(N+Fintype.card (Edge G)) := by
    simp only [Bag.Item,Bag.J,Fintype.card_sum,Fintype.card_fin]
  have hn : Fintype.card (Bag.Item G) ≤ (2+D)*N := by rw [he]; nlinarith
  have hi : c/(2+D) * Fintype.card (Bag.Item G) ≤ c*N := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have he' : (Fintype.card (Bag.Item G):ℝ) ≤ (2+(D:ℝ))*N := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left he' hc.le]
  have hk := (ENat.natCast_le_natCast.mpr (Nat.ceil_mono (Real.exp_le_exp.mpr hi))).trans
    (hr.trans (Bag.transfer G))
  have hx := hr.trans (exact_lift G)
  exact ⟨hb,hm,hx,hx.trans (Proof.xcPSD_le_xc _),fun ℓ => ⟨hl.trans (Odd.monotone G ℓ).1,
    hs.trans (Odd.monotone G ℓ).2⟩,le_trans (Nat.le_add_right _ _) he.ge,hn,
    Bag.positive G,hk,hk.trans (Proof.xcPSD_le_xc _)⟩
end Stable
