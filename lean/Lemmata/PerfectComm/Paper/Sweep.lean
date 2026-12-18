module

public import Lemmata.PerfectComm.Paper.Neighbors

@[expose] public section

/-! Testing maximal families of non-close vertices. A single bit in
reply is enough since the result of this protocol is a decision. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open StabGen (choices choices_size mem_choices)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {U X Y N : Finset α}
  {l : Logbook α} {f : Bool} {n L m a : ℕ}

def flag (X : Finset α) : Finset α := if X = ∅ then ∅ else univ

abbrev Tests (G : SimpleGraph α) (U : Finset α) (n : ℕ) :=
  Computes (game G) (fun K S => flag (common U K S)) n

lemma Tests.can (h : Tests G univ n) : Can (game G) n := by
  apply Computes.decide h
  intro K S _
  rw [disjoint_iff_inter_eq_empty]
  simp only [flag,common,inter_univ]
  by_cases eq : K ∩ S = ∅
  · simp [eq]
  · have ne := nonempty_iff_ne_empty.mpr eq
    obtain ⟨x,_⟩ := ne
    have hu : (univ : Finset α) ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,mem_univ _⟩
    simp [eq,hu]

omit [Fintype α] in
lemma covered (f : Bool) (G : SimpleGraph α) {K S : Finset α} (hp : game G K S)
    (sub : N ⊆ Y ∩ side f K S)
    (max : ∀ y ∈ Y ∩ side f K S, y ∉ N → ∃ x ∈ N, Close f l m a x y)
    (miss : Disjoint N (side (!f) K S)) (X : Finset α) :
    common (Y ∪ X) K S = common (neighbors G f l m a Y N ∪ X) K S := by
  apply Subset.antisymm _ (inter_subset_inter le_rfl (union_subset_union (neighbor_sub ..) le_rfl))
  intro y hy
  obtain ⟨both,union⟩ := mem_inter.mp hy
  obtain ⟨yk,ys⟩ := mem_inter.mp both
  refine mem_inter.mpr ⟨both,mem_union.mpr ?_⟩
  rcases mem_union.mp union with yy | yx
  · left
    have yi := common_side yk ys f
    have yn : y ∉ N := fun h => disjoint_left.mp miss h (common_side yk ys (!f))
    obtain ⟨x,xn,h⟩ := max y (mem_inter.mpr ⟨yy,yi⟩) yn
    have ne : x ≠ y := by rintro rfl; contradiction
    have adj := side_clique hp f (mem_inter.mp (sub xn)).2 yi ne
    exact mem_biUnion.mpr ⟨x,xn,mem_filter.mpr ⟨mem_nbr.mpr ⟨yy,adj⟩,h⟩⟩
  · exact .inr yx

def nameCost (a L : ℕ) := L * (2*a) + 1

/-- Send one maximal family, then test for a match. If the test fails
the continuation needs only the close neighbors and the other domains. -/
lemma pass (f : Bool) (X : Finset α) (pm : 0 < m) (len : slots f l ≤ m)
    (cap : Y.card < 2^L) (many : ∀ x ∈ Y, m ≤ a*hits f x l)
    (next : ∀ N ⊆ Y, N.card ≤ 2*a → Tests G (neighbors G f l m a Y N ∪ X) n) :
    Tests G (Y ∪ X) (nameCost a L + n) := by
  choose pick valid using fun I : Finset α => representatives l f m a (Y ∩ I)
  have since (I) : pick I ⊆ Y := (valid I).1.trans inter_subset_left
  have small (I) := packing_bound pm len (fun x hx => many x (since I hx)) (valid I).2.1
  let msg (I : Finset α) : choices Y (2*a) :=
    ⟨pick I,mem_choices.mpr ⟨since I,small I⟩⟩
  have size : Fintype.card (choices Y (2*a)) ≤ 2^(L*(2*a)) := by
    rw [Fintype.card_coe,pow_mul]
    exact (choices_size ..).trans (Nat.pow_le_pow_left cap _)
  apply Computes.ask (b:=1+n) f msg size (by unfold nameCost; omega)
  intro i
  let ans (I : Finset α) := decide (Disjoint i.val I)
  apply Computes.ask (a:=1) (b:=n) (!f) ans (by simp) le_rfl
  intro j
  have eq (I) (e : msg I = i) : i.val = pick I := congrArg Subtype.val e.symm
  cases j with
  | false =>
    apply Computes.done univ
    rintro K S ⟨⟨_,e⟩,hit⟩
    have no : ¬Disjoint i.val (side (!f) K S) := of_decide_eq_false hit
    obtain ⟨x,xi,other⟩ := not_disjoint_iff.mp no
    rw [eq _ e] at xi
    obtain ⟨xy,own⟩ := mem_inter.mp ((valid _).1 xi)
    have both : x ∈ K ∩ S := by cases f <;> exact mem_inter.mpr (by constructor <;> assumption)
    have pos : (common (Y ∪ X) K S).Nonempty :=
      ⟨x,mem_inter.mpr ⟨both,mem_union.mpr (.inl xy)⟩⟩
    exact ite_eq_right pos.ne_empty
  | true =>
    have h := mem_choices.mp i.property
    apply (next i.val h.1 h.2).mono (fun _ _ hp => hp.1.1) le_rfl
    rintro K S ⟨⟨hp,e⟩,miss⟩
    have dis : Disjoint i.val (side (!f) K S) := of_decide_eq_true miss
    rw [eq _ e] at dis ⊢
    exact congrArg flag (covered f G hp (valid _).1 (valid _).2.2 dis X)

end Lemmata.PerfectComm.Paper.Old
