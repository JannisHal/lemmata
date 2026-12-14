module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.XC

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Relabelling on an arbitrary finite pool and first moments of a layer. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

lemma push_card (p : ↥(perms G)) (T : Finset V) : (push p T).card = T.card :=
  card_image_of_injective _ p.val.injective

lemma push_fixed (p : ↥(perms G)) (h : Disjoint G S) : push p S = S := by
  apply eq_of_subset_of_card_le _ (push_card p S).ge
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  rw [fixed p u (fun hg => disjoint_left.mp h hg hu)]
  exact hu

lemma push_super (p : ↥(perms G)) (h : G ⊆ S) : push p S = S := by
  apply eq_of_subset_of_card_le _ (push_card p S).ge
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  by_cases hh : u ∈ G
  · exact h ((mem_perm p u).mpr hh)
  rwa [fixed p u hh]

lemma permutes (hs : S ⊆ G) (hu : U ⊆ G) (he : S.card = U.card) :
    ∃ p : ↥(perms G), push p S = U := by
  let A := S \ U
  let B := U \ S
  let e : ↥A ≃ ↥B := equivOfCardEq (card_sdiff_comm he)
  let f (x : V) := if h : x ∈ A then (e ⟨x,h⟩).val
     else if h : x ∈ B then (e.symm ⟨x,h⟩).val else x
  have hd (x : V) (ha : x ∈ A) (hb : x ∈ B) : False :=
    (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have ha (x : ↥A) : f x = (e x).val := by simp [f,x.property]
  have hb (x : ↥B) : f x = (e.symm x).val := by
    simp [f,show x.val ∉ A from fun h => hd _ h x.property,x.property]
  have hf : Function.Involutive f := by
    intro x
    by_cases h : x ∈ A
    · rw [ha ⟨x,h⟩,hb,e.symm_apply_apply]
    by_cases h' : x ∈ B
    · rw [hb ⟨x,h'⟩,ha,e.apply_symm_apply]
    simp [f,h,h']
  have hp : hf.toPerm f ∈ perms G := by
    intro x hx
    change f x = x
    simp [f,show x ∉ A from fun h => hx (hs (mem_sdiff.mp h).1),
      show x ∉ B from fun h => hx (hu (mem_sdiff.mp h).1)]
  let p : ↥(perms G) := ⟨hf.toPerm f,hp⟩
  refine ⟨p, eq_of_subset_of_card_le ?_ (by rw [push_card,he])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  change f y ∈ U
  by_cases h : y ∈ A
  · rw [ha ⟨y,h⟩]
    exact (mem_sdiff.mp (e ⟨y,h⟩).property).1
  have h' : y ∈ U := by by_contra hn; exact h (mem_sdiff.mpr ⟨hy,hn⟩)
  simp [f,h,h',show y ∉ B from fun hh => (mem_sdiff.mp hh).2 hy]

variable [Fintype V]

lemma orbit_const (hs : S ⊆ G) (hu : U ⊆ G) (he : S.card = U.card)
    (f : Finset V → ℝ) :
    avg (fun p : ↥(perms G) => f (push p U)) =
      avg (fun p : ↥(perms G) => f (push p S)) := by
  obtain ⟨p,rfl⟩ := permutes hs hu he
  simpa only [push_mul] using (right_avg (fun q => f (push q S)) p)

theorem orbit_layer (hs : S ⊆ G) (f : Finset V → ℝ) :
    avg (fun p : ↥(perms G) => f (push p S)) = layer G S.card f := by
  have he := layer_avg G S.card (fun U (p : ↥(perms G)) => f (push p U))
  rw [show layer G S.card (fun U => avg (fun p : ↥(perms G) => f (push p U))) =
      avg (fun p : ↥(perms G) => f (push p S)) from
    (layer_congr (g := fun _ => avg (fun p : ↥(perms G) => f (push p S)))
      (fun U hU => orbit_const hs (mem_powersetCard.mp hU).1
        (mem_powersetCard.mp hU).2.symm f)).trans (layer_const (card_le_card hs) _)] at he
  exact he.trans (avg_one fun p => by rw [push_layer,push_ground])

omit [DecidableEq V] [Fintype V] in
theorem layer_flip {α β : Type} (A : Finset α) (B : Finset β) (s m : ℕ)
    (f : Finset α → Finset β → ℝ) :
    layer A s (fun S => layer B m (f S)) =
      layer B m (fun T => layer A s (fun S => f S T)) := by
  unfold layer
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

omit [Fintype V] in
lemma layer_hit (hm : m ≤ G.card) {v : V} (hv : v ∈ G) :
    layer G m (fun S => test (v ∈ S)) = m/(G.card:ℝ) := by
  have h (w : V) (hw : w ∈ G) :
      layer G m (fun S => test (v ∈ S)) = layer G m (fun S => test (w ∈ S)) := by
    obtain ⟨p,hp⟩ := permutes (singleton_subset_iff.mpr hv)
      (singleton_subset_iff.mpr hw) (by simp)
    have hvw : p.val v = w := by simpa [push] using hp
    rw [← push_ground p,← push_layer p G m (fun S => test (w ∈ S)),push_ground]
    apply layer_congr
    intro S _
    rw [← hvw,push_mem]
  have hsum := sum_congr (s₁ := G) rfl h
  rw [sum_const,nsmul_eq_mul,← layer_sum G m G (fun w S => test (w ∈ S))] at hsum
  have hh : layer G m (fun S => ∑ w ∈ G, test (w ∈ S)) = m := by
    refine (layer_congr (g := fun _ => (m:ℝ)) ?_).trans (layer_const hm _)
    intro S hS
    obtain ⟨hs,hs'⟩ := mem_powersetCard.mp hS
    rw [test_count,filter_mem_eq_inter,inter_eq_right.mpr hs,hs']
  rw [hh] at hsum
  exact (eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨v,hv⟩).ne')).mpr
    (by rw [mul_comm]; exact hsum)

omit [Fintype V] in
lemma layer_overlap (hm : m ≤ G.card) (hf : F ⊆ G) :
    layer G m (fun E => ((E ∩ F).card:ℝ)) = F.card * (m/(G.card:ℝ)) := by
  have h : ∀ E : Finset V, ((E ∩ F).card:ℝ) = ∑ v ∈ F, test (v ∈ E) := by
    intro E
    rw [test_count,filter_mem_eq_inter,inter_comm]
  simp_rw [h]
  rw [layer_sum G m F (fun v E => test (v ∈ E)),
      sum_congr rfl (g := fun _ => m/(G.card:ℝ)) (fun _ hv => layer_hit hm (hf hv)),
      sum_const,nsmul_eq_mul]

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
