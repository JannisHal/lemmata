module

public import Lemmata.PerfectComm.Deterministic.Tree
public import Lemmata.PerfectComm.Deterministic.Stars

@[expose] public section

/-! All old positions can be served by one message encoding the union of
the reported anchor names. Duplicate positions need only be served once. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable {α : Type} {G F : SimpleGraph α} {U X D K V : Finset α}
  {l : Logbook α} {f : Bool} {A : Finset (Finset α)} {p : ℝ} {μ : α → ℝ}
  {m s r : ℕ}

def lane (l : Logbook α) (f : Bool) : Finset (Finset α) :=
  (l.filter (fun t => t.1 == f) |>.map Prod.snd).toFinset

@[simp] theorem lane_mem {T : Finset α} : T ∈ lane l f ↔ (f,T) ∈ l := by
  simp [lane]

theorem lane_size (l : Logbook α) (f : Bool) :
    (lane l f).card ≤ Lemmata.PerfectComm.Multi.slots f l := by
  induction l with
  | nil => simp [lane,Lemmata.PerfectComm.Multi.slots]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    by_cases h : f = g
    · subst g
      have eq : lane ((f,T)::l) f = insert T (lane l f) := by ext; simp
      rw [eq,Lemmata.PerfectComm.Multi.slots,ite_eq_left rfl,add_comm]
      exact (card_insert_le ..).trans (Nat.add_le_add_right ih _)
    · have eq : lane ((g,T)::l) f = lane l f := by ext; simp [h]
      simpa only [eq,Lemmata.PerfectComm.Multi.slots,ite_eq_right h,zero_add] using ih

theorem lane_hits {x : α} (pos : 0 < hits f x l) : ∃ T ∈ lane l f, x ∈ T := by
  induction l with
  | nil => simp [hits] at pos
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    by_cases h : f = g ∧ x ∈ T
    · exact ⟨T,by simp [h.1],h.2⟩
    · obtain ⟨S,hs,hx⟩ := ih (by simpa [hits,h] using pos)
      exact ⟨S,lane_mem.mpr (List.mem_cons.mpr (.inr (lane_mem.mp hs))),hx⟩

namespace Anchors
variable [Fintype α] [Labels α]

def errors (F : SimpleGraph α) (A : Finset (Finset α)) (D : Finset α) :=
  A.biUnion fun T => error F T D

omit [Fintype α] in
theorem errors_light (nn : NN μ) (hp : 0 ≤ p) (sd : D.card ≤ s)
    (len : A.card ≤ 2*m) (sp : ∀ T ∈ A, Sparse F μ T p) :
    Weighted.mass μ (errors F A D) ≤ (2*m:ℝ) * (s:ℝ)^3 * (6*p) := by
  have up := mass_union_le nn (I:=A) (f:=fun T => error F T D)
    (fun T ht => error_mass nn (sp T ht) hp D)
  refine up.trans ?_
  rw [← mul_assoc]
  have la : (A.card:ℝ) ≤ 2*m := by exact_mod_cast len
  have ds : (D.card:ℝ) ≤ s := by exact_mod_cast sd
  gcongr

def region (F : SimpleGraph α) (A : Finset (Finset α)) (D : Finset α) :=
  A.biUnion fun T => target F T D

theorem avoid (h : No9 F) (st : Fᶜ.IsClique (D : Set α)) (cl : F.IsClique (K : Set α))
    (A : Finset (Finset α)) :
    ∃ B ⊆ D, B.card ≤ 2*A.card ∧ K ∩ region F A D ⊆ shadow F univ B := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp [region]⟩
  | @insert T A ht ih =>
    obtain ⟨B,bd,bs,bk⟩ := ih
    obtain ⟨C,cd,cs,ck⟩ := cover h st cl T
    refine ⟨C ∪ B,union_subset cd bd,(card_union_le ..).trans ?_,?_⟩
    · rw [card_insert_of_notMem ht]; omega
    · unfold region
      rw [biUnion_insert,inter_union_distrib_left,shadow_join]
      exact union_subset_union (ck.trans (shadow_mono _ (subset_univ _) le_rfl)) bk

omit [Fintype α] in
theorem in_region {x : α} (occ : ∃ T ∈ A, x ∈ T)
    (seen : x ∈ shadow F X D) (outside : x ∉ errors F A D) : x ∈ region F A D := by
  obtain ⟨T,ta,xt⟩ := occ
  exact mem_biUnion.mpr ⟨T,ta,mem_sdiff.mpr
    ⟨mem_shadow.mpr ⟨xt,(mem_shadow.mp seen).2⟩,fun e => outside (mem_biUnion.mpr ⟨T,ta,e⟩)⟩⟩

def query (F : SimpleGraph α) (f : Bool) (V : Finset α) (A : Finset (Finset α))
    (D : Finset α) (m : ℕ) :=
  Tree.send V f (choices D (4*m)) fun B => region F A D \ shadow F univ B

theorem query_ok (h : No9 (color G f)) (st : (color G f)ᶜ.IsClique (D : Set α))
    (len : A.card ≤ 2*m) (sd : D.card+1 ≤ 2^r) (pr : 0 < r) (pm : 0 < m)
    (V : Finset α) :
    Checked G V (4*m*r) (query (color G f) f V A D m)
      (fun U B => B ⊆ D ∧ B.card ≤ 4*m ∧
        ∀ x ∈ U, x ∈ region (color G f) A D → x ∈ shadow (color G f) univ B) := by
  apply Checked.send (by positivity)
  · apply (choices_size ..).trans
    rw [mul_comm _ r,pow_mul 2 r]
    exact Nat.pow_le_pow_left sd _
  · intro K cl
    obtain ⟨B,bd,bs,bk⟩ := avoid h st cl A
    exact ⟨B,mem_choices.mpr ⟨bd,by omega⟩,disjoint_left.mpr
      fun x hx hx' => (mem_sdiff.mp hx').2 (bk (mem_inter.mpr ⟨hx,(mem_sdiff.mp hx').1⟩))⟩
  · intro B hb
    exact ⟨(mem_choices.mp hb).1,(mem_choices.mp hb).2,
      fun x hx hr => by_contra (fun bad => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨hr,bad⟩))⟩

end Anchors
end Lemmata.PerfectComm.StabGen
