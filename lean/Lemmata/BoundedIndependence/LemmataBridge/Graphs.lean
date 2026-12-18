module

public import Lemmata.BoundedIndependence.LemmataBridge.Core
public import Lemmata.XCLowerBounds.Defs

/-! Clique versus stable set. The PSD comparison and reduction obstruction
hold for every graph. The last theorem converts a weighted rectangle estimate
into an xc bound for Lemmata's actual stable-set polytope. It does not assume
that clique inequalities describe this polytope. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset LPPCP Lemmata.ExtendedFormulations Lemmata.XCLowerBounds
open scoped Classical
namespace LemmataBridge
variable {V X Y : Type} [DecidableEq V] {G : SimpleGraph V} {K : X → Finset V} {S : Y → Finset V}

def cliqueMatrix (K : X → Finset V) (S : Y → Finset V) : Matrix X Y ℝ :=
  fun x y => 1 - ((K x ∩ S y).card : ℝ)

theorem clique_binary (hk : ∀ x, G.IsClique (K x : Set V))
    (hs : ∀ y, G.IsIndepSet (S y : Set V)) (x : X) (y : Y) :
    cliqueMatrix K S x y = 0 ∨ cliqueMatrix K S x y = 1 := by
  have h : (K x ∩ S y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_inter.mp ha
    obtain ⟨hb,hb'⟩ := mem_inter.mp hb
    by_contra hn
    exact (G.isIndepSet_iff.mp (hs y)) ha' hb' hn ((G.isClique_iff.mp (hk x)) ha hb hn)
  rcases Nat.eq_zero_or_pos (K x ∩ S y).card with he|he
  · right; simp [cliqueMatrix,he]
  · left; simp [cliqueMatrix,le_antisymm h he]

/-- The order |V|+1 bound of the classical entrywise-square argument. -/
theorem clique_psd [Fintype V] (hk : ∀ x, G.IsClique (K x : Set V))
    (hs : ∀ y, G.IsIndepSet (S y : Set V)) :
    psdRank (cliqueMatrix K S) ≤ (Fintype.card V : ℕ∞) + 1 := by
  let t (x : X) (i : Option V) : ℝ := i.elim 1 fun v => if v ∈ K x then -1 else 0
  let u (y : Y) (i : Option V) : ℝ := i.elim 1 fun v => if v ∈ S y then 1 else 0
  have he (x : X) (y : Y) : cliqueMatrix K S x y = (∑ i, t x i * u y i)^2 := by
    have h : (∑ i, t x i * u y i) = cliqueMatrix K S x y := by
      rw [Fintype.sum_option]
      simp only [t,u,Option.elim_none,Option.elim_some,one_mul,ite_mul,zero_mul,neg_one_mul]
      rw [sum_ite_mem,univ_inter,Finset.sum_neg_distrib,sum_boole,filter_mem_eq_inter]
      exact (sub_eq_add_neg _ _).symm
    rw [h]; rcases clique_binary hk hs x y with h0|h1 <;> simp [*]
  simpa using psdRank_square (cliqueMatrix K S) t u he

/-- A polynomial-size strong reduction to a polynomial-size graph would
also bound the source PSD rank, even if the host and columns repeat. -/
theorem clique_obstruction [Fintype V] {A : Matrix X Y ℝ} {scalar : Bool} {r : ℕ}
    (hk : ∀ x, G.IsClique (K x : Set V)) (hs : ∀ y, G.IsIndepSet (S y : Set V))
    (h : Frontier.Represents A (cliqueMatrix K S) scalar r) :
    psdRank A ≤ r * ((Fintype.card V : ℕ∞) + 1) + r :=
  (represents_psd h).trans (add_le_add (mul_le_mul_of_nonneg_left (clique_psd hk hs) zero_le) le_rfl)

abbrev Stable (G : SimpleGraph V) := {s : Finset V // G.IsIndepSet (s : Set V)}

def vertex (G : SimpleGraph V) (s : Stable G) (v : V) : ℝ := if v ∈ s.val then 1 else 0

theorem stable_hull (G : SimpleGraph V) :
    convexHull ℝ (Set.range (vertex G)) = stabPolytope G := by
  unfold stabPolytope
  congr 1
  ext z
  constructor
  · rintro ⟨s,rfl⟩; exact ⟨s.val,s.property,rfl⟩
  · rintro ⟨s,h,rfl⟩; exact ⟨⟨s,h⟩,rfl⟩

/-- Edge rows can be substituted for `K`; maximality is not needed. -/
theorem stable_cover [Fintype V] [Nonempty V] (hk : ∀ x, G.IsClique (K x : Set V)) :
    rectangleCoverNumber (support (cliqueMatrix K (fun s : Stable G => s.val))) ≤
      xc (stabPolytope G) := by
  let h (x : X) : (V → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ 1 -
    (∑ v ∈ K x, (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ)).toAffineMap
  have he (x : X) (s : Stable G) : h x (vertex G s) = cliqueMatrix K Subtype.val x s := by
    change 1 - (∑ v ∈ K x, (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ)) (vertex G s) = _
    simp [LinearMap.sum_apply,vertex,cliqueMatrix]
  have hv (x : X) (s : Stable G) : 0 ≤ h x (vertex G s) := by
    rw [he]
    rcases clique_binary hk (S := fun t : Stable G => t.val) (fun t => t.property) x s with h0|h1
    · exact h0.ge
    · exact h1.symm ▸ zero_le_one
  obtain ⟨v⟩ := ‹Nonempty V›
  let a : Stable G := ⟨∅,by simp [SimpleGraph.isIndepSet_iff]⟩
  let b : Stable G := ⟨{v},by simp [SimpleGraph.isIndepSet_iff]⟩
  have hab : vertex G a ≠ vertex G b := by
    intro eq
    simpa [vertex,a,b] using congrFun eq v
  have hb := slack_cover_bound h (vertex G) hv ⟨a,b,hab⟩
  have eq : slackMatrix h (vertex G) = cliqueMatrix K Subtype.val := by ext x s; exact he x s
  rwa [eq,stable_hull] at hb

/-- The numerical interface of the paper's weighted rectangle argument.
The hypotheses are the total supported weight and a per-rectangle cap. -/
theorem weighted_xc [Fintype V] [Nonempty V] [Fintype X]
    (hk : ∀ x, G.IsClique (K x : Set V)) (w : X × Stable G → ℝ) {a c : ℝ}
    (hc : 0 < c) (hw : ∀ p, 0 ≤ w p)
    (total : a ≤ ∑ p, (support (cliqueMatrix K (fun s : Stable G => s.val))).indicator w p)
    (rect : ∀ (A : Set X) (B : Set (Stable G)),
      A ×ˢ B ⊆ support (cliqueMatrix K Subtype.val) → ∑ p, (A ×ˢ B).indicator w p ≤ c) :
    (⌈a/c⌉₊ : ℕ∞) ≤ xc (stabPolytope G) := by
  apply le_trans _ (stable_cover hk)
  apply enat_le_of_forall_nat
  intro r hr
  obtain ⟨A,B,hAB⟩ := rectangleCoverNumber_le_iff.mp hr
  have hh := total.trans (weightedCover_bound _ A B w c hAB hw rect)
  rw [Fintype.card_fin] at hh
  exact ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr ((div_le_iff₀ hc).mpr hh))

end LemmataBridge
