module

public import Lemmata.PerfectComm.Paper.SampledTree

@[expose] public section

/-! The disjoint and match leaves of Section 6. The predicates on Alice's
and Bob's inputs are kept separate, including at a node where one of them
is empty. At a disjoint leaf R is the set marked by Bob. At a match leaf
both players' own messages certify the same vertex. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Leaf
open Finset Classical StabGen
open Lemmata.PerfectComm (digits)
variable {α : Type} {G : SimpleGraph α} {U R : Finset α}
  {A B : Finset α → Prop} {V : Tree α Unit} {m k : ℕ}

abbrev Transcript (α : Type) := Tree α (Option α)

inductive Valid : (Finset α → Prop) → (Finset α → Prop) → Transcript α → Prop where
  | apart {A B : Finset α → Prop} {R : Finset α}
      (left : ∀ K, A K → K ⊆ R) (right : ∀ S, B S → Disjoint S R) :
      Valid A B (.done R none)
  | found {A B : Finset α → Prop} {v : α}
      (left : ∀ K, A K → v ∈ K) (right : ∀ S, B S → v ∈ S) :
      Valid A B (.done ∅ (some v))
  | alice {A B : Finset α → Prop} {k : ℕ} {T : Fin k → Transcript α}
      (I : Fin k → Finset α → Prop) (safe : ∀ K, A K → ∃ i, I i K)
      (steps : ∀ i, Valid (fun K => A K ∧ I i K) B (T i)) :
      Valid A B (.ask true k (fun _ => ∅) T)
  | bob {A B : Finset α → Prop} {k : ℕ} {T : Fin k → Transcript α}
      (I : Fin k → Finset α → Prop) (safe : ∀ S, B S → ∃ i, I i S)
      (steps : ∀ i, Valid A (fun S => B S ∧ I i S) (T i)) :
      Valid A B (.ask false k (fun _ => ∅) T)

def response (U R : Finset α) : Option ↥U → Transcript α
  | none => .done (U ∪ R) none
  | some v => .ask true 2 (fun _ => ∅) (fun i =>
      if i = 0 then .done ((U \ {v.val}) ∪ R) none else .done ∅ (some v.val))

/-- Once the remaining set is a clique, Bob can name its unique stable
vertex, if there is one, and Alice can answer the membership test. -/
def close (U R : Finset α) : Transcript α :=
  .ask false (Fintype.card (Option ↥U)) (fun _ => ∅)
    fun i => response U R ((Fintype.equivFin (Option ↥U)).symm i)

def reports (U : Finset α) : Option ↥U → Finset α → Prop
  | none,S => Disjoint S U
  | some v,S => v.val ∈ S ∧ Disjoint S (U \ {v.val})

lemma reports_some {S : Finset α} (cl : G.IsClique (U : Set α))
    (st : G.IsIndepSet (S : Set α)) : ∃ v, reports U v S := by
  by_cases h : Disjoint S U
  · exact ⟨none,h⟩
  obtain ⟨v,vs,vu⟩ := not_disjoint_iff.mp h
  refine ⟨some ⟨v,vu⟩,vs,disjoint_left.mpr ?_⟩
  intro x xs hx
  obtain ⟨xu,ne⟩ := mem_sdiff.mp hx
  have xne : x ≠ v := fun e => ne (mem_singleton.mpr e)
  exact st xs vs xne (cl xu vu xne)

lemma valid_close (cl : G.IsClique (U : Set α)) (st : ∀ S, B S → G.IsIndepSet (S : Set α))
    (left : ∀ K, A K → K ⊆ U ∪ R) (right : ∀ S, B S → Disjoint S R) :
    Valid A B (close U R) := by
  let e := Fintype.equivFin (Option ↥U)
  apply Valid.bob (fun i => reports U (e.symm i))
  · intro S bs
    obtain ⟨v,hv⟩ := reports_some cl (st S bs)
    exact ⟨e v,by simpa using hv⟩
  intro i
  change Valid A (fun S => B S ∧ reports U (e.symm i) S) (response U R (e.symm i))
  cases e.symm i with
  | none => exact .apart left fun S h => disjoint_union_right.mpr ⟨h.2,right S h.1⟩
  | some v =>
    apply Valid.alice (fun i K => if i = 0 then v.val ∉ K else v.val ∈ K)
    · intro K _
      by_cases h : v.val ∈ K
      · exact ⟨1,by simpa using h⟩
      exact ⟨0,by simpa using h⟩
    intro j
    by_cases zero : j = 0
    · simp only [zero,↓reduceIte]
      refine .apart ?_ fun S h => disjoint_union_right.mpr ⟨h.2.2,right S h.1⟩
      intro K h x hx
      rcases mem_union.mp (left K h.1 hx) with xu|xr
      · exact mem_union_left _ (mem_sdiff.mpr ⟨xu,fun eq => h.2 (mem_singleton.mp eq ▸ hx)⟩)
      exact mem_union_right _ xr
    · simp only [zero,↓reduceIte]
      exact .found (fun _ h => h.2) (fun _ h => h.2.1)

/-- Accumulate Bob's exclusions. All vertices outside the remaining
set and Bob's exclusions have been excluded by Alice. -/
def mark : Tree α Unit → Finset α → Transcript α
  | .done U _,R => close U R
  | .ask f k D T,R => .ask f k (fun _ => ∅)
      fun i => mark (T i) (if f then R else R ∪ D i)

lemma valid_mark {P : Finset α → Unit → Prop} (h : Checked G U m V P)
    (last : ∀ X v, P X v → G.IsClique (X : Set α))
    (cl : ∀ K, A K → G.IsClique (K : Set α)) (st : ∀ S, B S → G.IsIndepSet (S : Set α))
    (left : ∀ K, A K → K ⊆ U ∪ R) (right : ∀ S, B S → Disjoint S R) :
    Valid A B (mark V R) := by
  induction h generalizing A B R with
  | done hp => exact valid_close (last _ _ hp) st left right
  | @ask U P f k a b c D T pos sz bd safe _ ih =>
    rw [mark]
    cases f
    · apply Valid.bob (fun i S => Disjoint S (D i))
        (fun S bs => safe S (LP.stable_clique (st S bs)))
      intro i
      apply ih i last cl (fun S h => st S h.1)
      · intro K hk x hx
        have := left K hk hx
        simp only [Bool.false_eq_true,↓reduceIte,mem_union,mem_sdiff] at this ⊢
        tauto
      exact fun S h => disjoint_union_right.mpr ⟨right S h.1,h.2⟩
    · apply Valid.alice (fun i K => Disjoint K (D i)) (fun K ak => safe K (cl K ak))
      intro i
      apply ih i last (fun K h => cl K h.1) st _ right
      intro K h x hx
      rcases mem_union.mp (left K h.1 hx) with u|r
      · exact mem_union_left _ (mem_sdiff.mpr ⟨u,disjoint_left.mp h.2 hx⟩)
      exact mem_union_right _ r

variable [Fintype α]

theorem valid (h : Checked G univ m V (StabGen.Finish.End G)) :
    Valid (fun K => G.IsClique (K : Set α)) (fun S => G.IsIndepSet (S : Set α)) (mark V ∅) :=
  valid_mark h (fun _ _ => id) (fun _ => id) (fun _ => id)
    (fun K _ => (subset_univ K).trans subset_union_left) (by simp)

theorem mark_leaves (T : Tree α Unit) (R : Finset α) :
    (mark T R).leaves ≤ T.leaves * (2*(Fintype.card α+1)) := by
  induction T generalizing R with
  | done U =>
    rw [mark,close,Tree.leaves,Tree.leaves,one_mul]
    have two (v : Option ↥U) : (response U R v).leaves ≤ 2 := by
      cases v <;> simp [response,Tree.leaves,Fin.sum_univ_two]
    apply (sum_le_sum (fun i _ => two ((Fintype.equivFin (Option ↥U)).symm i))).trans
    simp only [sum_const,card_univ,Fintype.card_fin,Fintype.card_option,Fintype.card_coe,
      smul_eq_mul]
    have := card_le_univ U
    omega
  | ask f k D T ih =>
    rw [mark,Tree.leaves,Tree.leaves,sum_mul]
    exact sum_le_sum fun i _ => ih i _

theorem mark_nodes (T : Tree α Unit) (R : Finset α) :
    (mark T R).nodes ≤ T.nodes * (4*(Fintype.card α+1)) := by
  induction T generalizing R with
  | done U =>
    rw [mark,close,Tree.nodes,Tree.nodes,one_mul]
    have three (v : Option ↥U) : (response U R v).nodes ≤ 3 := by
      cases v <;> simp [response,Tree.nodes,Fin.sum_univ_two]
    apply (Nat.add_le_add_left (sum_le_sum
      (fun i _ => three ((Fintype.equivFin (Option ↥U)).symm i))) 1).trans
    simp only [sum_const,card_univ,Fintype.card_fin,Fintype.card_option,Fintype.card_coe,
      smul_eq_mul]
    have := card_le_univ U
    omega
  | ask f k D T ih =>
    rw [mark,Tree.nodes,Tree.nodes,add_mul,one_mul,sum_mul]
    exact Nat.add_le_add (by omega) (sum_le_sum fun i _ => ih i _)

end Lemmata.PerfectComm.Paper.Leaf
