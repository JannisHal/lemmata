module

public import Lemmata.BoundedIndependence.LPPCP.Coset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm

/-! Permutation averaging and counting for the regular tripartite construction.
The slots are grouped into n groups of L. A thin set of j slots uses at most j/2
groups. The count below deliberately allows *all* subsets of those groups. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Host
variable {n L m j : ℕ}

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
abbrev layer (m j : ℕ) := powersetCard j (univ : Mask m)

lemma layer_card (m j : ℕ) : (layer m j).card = m.choose j := by simp [layer]
@[simp] lemma mem_layer (S : Mask m) : S ∈ layer m j ↔ S.card = j := by simp [layer]

lemma permute_layer (σ : Perm m) (F : Mask m → ℝ) :
    ∑ S ∈ layer m j, F (S.map σ.toEmbedding) = ∑ S ∈ layer m j, F S := by
  apply sum_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
  · simp
  · simp
  · intro S _; ext i; simp
  · intro S _; ext i; simp
  · intro S _; rfl

lemma average_image (S : Mask m) (hj : S.card = j) (F : Mask m → ℝ) :
    (m.choose j:ℝ) * (Law.uniform (Perm m)).avg (fun σ => F (S.map σ.toEmbedding)) =
      ∑ T ∈ layer m j, F T := by
  let μ := Law.uniform (Perm m)
  have he (T : Mask m) (hT : T ∈ layer m j) :
      μ.avg (fun σ => F (S.map σ.toEmbedding)) = μ.avg (fun σ => F (T.map σ.toEmbedding)) := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq S T (hj.trans (mem_layer T |>.mp hT).symm)
    subst T; symm
    apply Fintype.sum_equiv (Equiv.mulRight τ)
    intro σ; dsimp only; rw [map_map]; rfl
  calc
    _ = ∑ _T ∈ layer m j, μ.avg (fun σ => F (S.map σ.toEmbedding)) := by
      rw [sum_const, nsmul_eq_mul, layer_card]
    _ = ∑ T ∈ layer m j, μ.avg (fun σ => F (T.map σ.toEmbedding)) := sum_congr rfl he
    _ = _ := by
      rw [← Law.sum μ (layer m j) (fun σ T => F (T.map σ.toEmbedding))]
      simp_rw [permute_layer, Law.const]

/-- Slot projection; there are L slots for each vertex. -/
def group (n L : ℕ) (i : Fin (n*L)) : Fin n := (finProdFinEquiv.symm i : Fin n × Fin L).1

def slots (L : ℕ) (H : Mask n) := (univ : Mask (n*L)).filter fun i => group n L i ∈ H

lemma slots_card (L : ℕ) (H : Mask n) : (slots L H).card = H.card * L := by
  have he : slots L H = (H ×ˢ (univ : Mask L)).map finProdFinEquiv.toEmbedding := by
    ext i; simp [slots, group]
  rw [he]; simp

def thin (n L : ℕ) (S : Mask (n*L)) : ℝ :=
  if (S.image (group n L)).card ≤ S.card/2 then 1 else 0
lemma thin_nn (S : Mask (n*L)) : 0 ≤ thin n L S := by unfold thin; split <;> simp

def thinCount (n L j : ℕ) := ∑ S ∈ layer (n*L) j, thin n L S

lemma thin_count (hj : j ≤ n) : thinCount n L j ≤ (n.choose (j/2) : ℝ)*((2:ℝ)^L)^j := by
  let F := fun (H : Mask n) (S : Mask (n*L)) => if S ⊆ slots L H then (1:ℝ) else 0
  have hf (H S) : 0 ≤ F H S := by unfold F; split <;> norm_num
  have cover (S : Mask (n*L)) (hS : S ∈ layer (n*L) j) :
      thin n L S ≤ ∑ H ∈ layer n (j/2), F H S := by
    unfold thin; rw [mem_layer] at hS; rw [hS]; split
    · next h =>
      obtain ⟨H,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) h
        (by simp; omega : j/2 ≤ (univ : Mask n).card)
      have he : S ⊆ slots L H := fun i hi => mem_filter.mpr ⟨mem_univ _, hs (mem_image_of_mem _ hi)⟩
      apply le_trans _ (single_le_sum (f := fun H => F H S) (fun H _ => hf H S) ((mem_layer H).mpr hc))
      simp [F, he]
    · exact sum_nonneg fun _ _ => hf _ _
  have hs (H : Mask n) (hh : H ∈ layer n (j/2)) :
      ∑ S ∈ layer (n*L) j, F H S ≤ ((2:ℝ)^L)^j := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ => hf H S))
    have he : univ.filter (fun S => S ⊆ slots L H) = (slots L H).powerset := by ext; simp
    unfold F; rw [← sum_filter, he, sum_const, card_powerset, slots_card, (mem_layer _).mp hh,
      nsmul_eq_mul, mul_one, Nat.mul_comm, pow_mul]
    push_cast; exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  apply le_trans (sum_le_sum cover); rw [sum_comm]
  apply le_trans (sum_le_sum hs); rw [sum_const, layer_card, nsmul_eq_mul]
end LPPCP.Host
