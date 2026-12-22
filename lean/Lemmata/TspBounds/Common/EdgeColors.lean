module

public import Lemmata.TspBounds.Common.Road

@[expose] public section

namespace Lemmata.TspBounds

/-! A finite indexed road of maximum degree d is covered by 2d+1
matchings. We allow repeated edges in this general statement. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] {G : Road V E} {d : ℕ}

def endpoint (G : Road V E) (e : E) (v : V) := G.src e = v ∨ G.dst e = v
instance (e : E) (v : V) : Decidable (G.endpoint e v) := by unfold endpoint; infer_instance

def incident (G : Road V E) (v : V) := univ.filter fun e => G.endpoint e v

lemma incident_bound (G : Road V E) (v : V) :
    #(G.incident v) ≤ G.deg (fun _ => 1) v := by
  rw [incident,card_filter]
  refine sum_le_sum fun e _ => ?_
  split
  next h => rcases h with he|he <;> simp [inc,mark,he]
  next => exact Nat.zero_le _

def Matching (G : Road V E) (S : Finset E) : Prop :=
  ∀ e ∈ S, ∀ b ∈ S, ∀ v, G.endpoint e v → G.endpoint b v → e = b

lemma colors_on (h : ∀ v, G.deg (fun _ => 1) v ≤ d) (S : Finset E) :
    ∃ c : E → Fin (2*d+1), ∀ e ∈ S, ∀ b ∈ S, ∀ v,
      G.endpoint e v → G.endpoint b v → c e = c b → e = b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert e S hn ih =>
    obtain ⟨c,hc⟩ := ih
    let B := G.incident (G.src e) ∪ G.incident (G.dst e)
    have hb : #(B.image c) < #(univ : Finset (Fin (2*d+1))) := by
      have hh := (card_union_le _ _).trans (Nat.add_le_add
        ((G.incident_bound (G.src e)).trans (h _)) ((G.incident_bound (G.dst e)).trans (h _)))
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (card_image_le.trans hh) (by omega)
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hb
    let u (b : E) := if b = e then j else c b
    have hu (b) (hbe : b ≠ e) (v) (he : G.endpoint e v) (hb : G.endpoint b v) :
        u e ≠ u b := by
      have hm : b ∈ B := by
        rcases he with rfl|rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb⟩)
      simp only [u,ite_true,ite_eq_right hbe]
      exact fun heq => hj (mem_image.mpr ⟨b,hm,heq.symm⟩)
    refine ⟨u,?_⟩
    intro a ha b hb v hv hw heq
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact (hu b (ne_of_mem_of_not_mem hb' hn) v hv hw heq).elim
    · exact (hu a (ne_of_mem_of_not_mem ha' hn) v hw hv heq.symm).elim
    · apply hc _ ha' _ hb' v hv hw
      simpa [u,ne_of_mem_of_not_mem ha' hn,ne_of_mem_of_not_mem hb' hn] using heq

theorem colors (h : ∀ v, G.deg (fun _ => 1) v ≤ d) :
    ∃ c : E → Fin (2*d+1), ∀ j, G.Matching (univ.filter fun e => c e = j) := by
  obtain ⟨c,hc⟩ := colors_on h univ
  refine ⟨c,fun j e he b hb v h₁ h₂ =>
    hc _ (mem_univ _) _ (mem_univ _) _ h₁ h₂ (((mem_filter.mp he).2).trans (mem_filter.mp hb).2.symm)⟩

end TspCount.Road
