module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Splice
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Describe a 2-factor by the two neighbors at each vertex. To orient
it, match each vertex to one incident edge by Hall's theorem. The
matching prohibits two-cycles. Every vertex then has indegree one.
-/
variable {V : Type} {G : SimpleGraph V}

structure Factor (G : SimpleGraph V) where
  nb : V → Finset V
  two : ∀ x, (nb x).card = 2
  symm : ∀ {x y}, y ∈ nb x → x ∈ nb y
  sub : ∀ {x y}, y ∈ nb x → G.Adj x y

namespace Factor
variable (F : Factor G) {x y z w : V}

lemma cases_two (hx : x ∈ F.nb w) (hy : y ∈ F.nb w) (hxy : x ≠ y)
    (hz : z ∈ F.nb w) : z = x ∨ z = y := by
  classical
  have he : ({x,y} : Finset V) = F.nb w := by
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      exact ha.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
    · simp [F.two,hxy]
  simpa only [← he,mem_insert,mem_singleton] using hz

variable [DecidableEq V]

def pairs (x : V) := (F.nb x).image (fun y => ({x,y} : Finset V))

lemma pairs_card (x : V) : (F.pairs x).card = 2 := by
  have hi : Set.InjOn (fun y => ({x,y} : Finset V)) ↑(F.nb x) := by
    intro a ha b _ he
    change ({x,a} : Finset V) = {x,b} at he
    have hh : a ∈ ({x,b} : Finset V) := by rw [← he]; simp
    simpa [(F.sub ha).ne.symm] using hh
  rw [pairs,card_image_of_injOn hi,F.two]

lemma count_pair (S : Finset V) (e : Finset V) (he : e ∈ S.biUnion F.pairs) :
    (S.filter (fun x => e ∈ F.pairs x)).card ≤ 2 := by
  have hh : S.filter (fun x => e ∈ F.pairs x) ⊆ e := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).2
    simp
  refine (card_le_card hh).trans ?_
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  simp [(F.sub hy).ne]

lemma hall (S : Finset V) : S.card ≤ (S.biUnion F.pairs).card := by
  let T := S.biUnion F.pairs
  have he (x : V) (hx : x ∈ S) : (T.filter (fun e => e ∈ F.pairs x)).card = 2 := by
    have hh : F.pairs x ⊆ T := fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩
    rw [filter_mem_eq_inter,inter_eq_right.mpr hh,F.pairs_card]
  have h : S.card * 2 ≤ T.card * 2 := calc
    _ = ∑ x ∈ S, (T.filter (fun e => e ∈ F.pairs x)).card := (sum_const_nat he).symm
    _ = ∑ e ∈ T, (S.filter (fun x => e ∈ F.pairs x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ T, (2:ℕ) := sum_le_sum fun e he => F.count_pair _ _ he
    _ = _ := by simp
  exact Nat.le_of_mul_le_mul_right h (by decide)

variable [Fintype V]

lemma orient : ∃ p : Equiv.Perm V, (∀ i, p i ∈ F.nb i) ∧ ∀ i, p i ≠ p.symm i := by
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' F.pairs).mp F.hall
  choose r hr hh using fun i => mem_image.mp (he i)
  have hn (i : V) : r (r i) ≠ i := by
    intro hi
    have heq : f (r i) = f i := by rw [← hh,← hh i,hi,pair_comm]
    exact (F.sub (hr i)).ne (hf heq).symm
  have hi : Function.Injective r := by
    intro i j hij
    have hj : j ∈ F.nb (r i) := hij.symm ▸ (F.symm (hr j))
    rcases F.cases_two (F.symm (hr i)) (hr (r i)) (hn i).symm hj with rfl|h
    · rfl
    · exact (hn j (by rw [← hij,← h])).elim
  let p := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi)
  refine ⟨p,hr,?_⟩
  intro i h
  exact hn i (show p (p i) = i by rw [h,p.apply_symm_apply])

end Factor

end FixedHost.Rank.Graphic
