module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Backbone

/-! A single Hamiltonian encoding of an assignment works for every price vector.
Insert a nonmatching pattern at a disagreeing literal. Matching patterns are
inserted at their own docks. There is only one matching pattern per XOR row. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.TSP.Layout
variable {V I C : Type} (L : Layout V I C) (y : V → Bool)

/-- The anchor is either a dock or the first port of a slot. -/
def place (c : C) (a : Base V I C) :=
  (L.present y c ∧ a = .inr c) ∨
    ∃ v i, L.test v i = c ∧ y v ≠ L.bit v i ∧ a = base v (.port i (y v))

lemma place_exists (c : C) : ∃ a, L.place y c a := by
  by_cases h : L.present y c
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  · unfold present at h; push Not at h
    obtain ⟨v,i,hi,he⟩ := h
    exact ⟨_,.inr ⟨v,i,hi,he,rfl⟩⟩

lemma place_inj {a : C → Base V I C} (ha : ∀ c, L.place y c (a c)) : Function.Injective a := by
  intro c d h
  have hc := ha c; have hd := ha d
  unfold place base at hc hd
  grind

lemma place_cost (T : Tour (V ⊕ C)) (c : C) {a : Base V I C} (ha : L.place y c a)
    (free : C → Prop) :
    (L.allowed free (.inl a) (extra c) ↔ (L.present y c → free c)) ∧
      L.allowed free (extra c) (.inl (L.walk y T a)) := by
  rcases ha with ⟨hp,rfl⟩|⟨v,i,ht,hn,rfl⟩
  · constructor
    · simp [allowed,ok,dock,P,site,base,hp]
    · rw [walk]; cases T.val (.inr c) <;> simp [allowed,ok,entry,base]
  · have hn' : ¬L.present y c := fun hp => hn (hp v i ht)
    have he : (!y v) = L.bit v i := by cases hy : y v <;> cases hb : L.bit v i <;> simp_all
    refine ⟨iff_of_true ?_ (fun h => (hn' h).elim),?_⟩
    · exact ⟨.inr (.inr ⟨by rw [ht],hn⟩),.inr (.inr ⟨v,i,_,rfl,ht⟩)⟩
    · rw [base,walk,ite_eq_left rfl]
      exact ⟨.inl rfl,.inr (.inr ⟨by rw [ht],he⟩)⟩

/-- Exact defect count on the directed graph, with the tour chosen *before* `free`. -/
theorem encode [Fintype V] [Fintype I] [Fintype C] : ∃ U : Tour (Node V I C),
    ∀ free : C → Prop, defects (L.allowed free) U = ∑ c, penalty (L.present y c → free c) := by
  classical
  let T := Tour.someTour (V ⊕ C)
  choose a ha using L.place_exists y
  have hinj := L.place_inj y ha
  obtain ⟨U,hin,hout,hskip⟩ := (L.backbone y T).insert a hinj
  refine ⟨U,fun free => ?_⟩
  let f := fun z : Node V I C => penalty (L.allowed free z (U.val z))
  have he (c) := L.place_cost y T c (ha c) free
  have hz (c) : f (.inr c) = 0 := by
    unfold f; rw [hout]; exact penalty_yes (he c).2
  have ha' (c) : f (.inl (a c)) = penalty (L.present y c → free c) := by
    unfold f; rw [hin,show L.allowed free (.inl (a c)) (.inr c) ↔ _ from (he c).1]
  change ∑ z, f z = _
  rw [Fintype.sum_sum_type,sum_eq_zero (fun c _ => hz c),add_zero]
  rw [← sum_subset (subset_univ (univ.image a)) (f := fun z => f (.inl z)),sum_image hinj.injOn]
  · exact sum_congr rfl fun c _ => ha' c
  · intro z _ hn
    have h : z ∉ Set.range a := by rintro ⟨c,rfl⟩; exact hn (mem_image_of_mem _ (mem_univ c))
    unfold f; rw [hskip _ h]; exact penalty_yes (L.walk_ok y T free z)

/-- The symmetric encoding. -/
theorem encode_metric [Fintype V] [Fintype I] [Fintype C] (hV : 3 ≤ Fintype.card (Node V I C)) :
    ∃ (U : Tour (City (Node V I C))) (z : City (Node V I C)), ∀ free : C → Prop,
      length (metric (L.allowed free)) U = Fintype.card (City (Node V I C)) +
        ((∑ c, penalty (L.present y c → free c) : ℕ) : ℝ) ∧
      (metric (L.allowed free)).d z (U.val z) = 1 := by
  obtain ⟨T,ht⟩ := L.encode y
  obtain ⟨U,he,hu⟩ := lift_tour T
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Node V I C))
  refine ⟨U,(x,0),fun free => ⟨by rw [metric,length_graph _ _ U (cities hV),hu,ht],?_⟩⟩
  rw [he]; simp [metric,ofGraph,cheap]
end LPPCP.TSP.Layout
