module

public import Lemmata.BoundedIndependence.Stable.Tanner
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A recursive family, one constant local parity table, and arbitrary names
for local views. None of these data depend on the objective shift. -/
noncomputable section
open Finset FixedHost.Rank Lemmata.ExtendedFormulations
open OAI.UniqueGamesTheorem.Foundations.PCP ExpanderFamily
open scoped Classical
namespace Stable.Tanner
variable {k : ℕ}

lemma relabel {P Q Y : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    [DecidableEq Y] (e : P ≃ Q) (S : Q → Finset Y) {d L : ℕ}
    (hu : ∀ y, (univ.filter fun q => y ∈ S q).card = L) (hi : IndependentTo S d) :
    (∀ y, (univ.filter fun p => y ∈ (S ∘ e) p).card ≤ L) ∧ IndependentTo (S ∘ e) d := by
  have eq (s : Finset P) (y) : (s.filter fun p => y ∈ (S ∘ e) p).card =
      ((s.image e).filter fun q => y ∈ S q).card := by
    apply card_equiv e
    intro p; simp
  constructor
  · intro y
    rw [eq]; exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hu y).le
  · intro s hs hd
    obtain ⟨y,hy⟩ := hi (s.image e) ((nonempty_iff_ne_empty.mpr hs).image _).ne_empty
      (card_image_le.trans hd)
    exact ⟨y,by rw [eq]; exact hy⟩

structure Recipe (k : ℕ) where
  M : ℕ
  pos : 0 < M
  F : Family (M:ℝ)⁻¹
  n : ℕ
  hn : 0 < n
  partition : Fin (6*n) × Fin k ≃ F.PortType × Fin M
  localRows : F.PortType × Fin M → Finset (Fin (3*n))
  triple : ∀ i, (localRows i).card = 3
  occ : ∀ y, (univ.filter fun p => y ∈ localRows p).card ≤ 6*k
  dist : IndependentTo localRows (2 * Fintype.card F.PortType)

/-- The only use of probabilistic parity tables in this route is at a
single constant size, determined by k, not by the number of vertices. -/
theorem recipes (hk : 0 < k) : Nonempty (Recipe k) := by
  let L := 6*k
  let A := 1024*L^2
  let M := L*A
  have hL : 0 < L := by unfold L; positivity
  have hA : 0 < A := by unfold A; positivity
  have hm : 0 < M := Nat.mul_pos hL hA
  obtain ⟨F⟩ := families (show 0 < (M:ℝ)⁻¹ by positivity)
  let D := Fintype.card F.PortType
  let n := A*D
  have hn : 0 < n := Nat.mul_pos hA Fintype.card_pos
  have hc : Fintype.card (F.PortType × Fin M) = L*n := by
    rw [Fintype.card_prod,Fintype.card_fin]; unfold n M D; ring
  let e : F.PortType × Fin M ≃ Fin (L*n) := Fintype.equivOfCardEq (by rw [hc,Fintype.card_fin])
  let φ : Fin (6*n) × Fin k ≃ F.PortType × Fin M := Fintype.equivOfCardEq (by
    rw [hc,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; unfold L; ring)
  obtain ⟨S,hs,hu,_,hi⟩ := regular_supply (d := D) hL hn le_rfl
  obtain ⟨hu',hi'⟩ := relabel e S hu hi
  exact ⟨⟨M,hm,F,n,hn,φ,S ∘ e,fun p => hs (e p),hu',hi'⟩⟩

namespace Recipe
variable (R : Recipe k)

def group (i : ℕ) : (Vertex i × Fin (6*R.n)) × Fin k ≃ Vertex i × (R.F.PortType × Fin R.M) :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) R.partition)

def array (i : ℕ) := checks (parallel (R.F.graph i) R.M) R.localRows

def cost := ExpanderFamily.growth * (2*R.M) * (6*R.n) * 2^(k*6)
def stage (N : ℕ) := level (2*R.M*(N/R.cost))
abbrev Labels (N : ℕ) := Charts (R.group (R.stage N)) (R.array (R.stage N)) 6 N

theorem independent_at (i d : ℕ) (hd : 2*R.M*d ≤ Fintype.card (Vertex i)) :
    IndependentTo (R.array i) (2*d) := by
  have hm := R.pos
  let : NeZero R.M := ⟨hm.ne'⟩
  refine independent _ _ (parallel_cert _ hm (R.F.spec i)) (by positivity) R.F.lt ?_ R.dist ?_
  · rw [Fintype.card_prod,Fintype.card_fin]
    push_cast
    have hp : (R.M:ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  · rw [le_inv_mul_iff₀ (by positivity)]
    have he : 2 * (R.M:ℝ) * d ≤ (Fintype.card (Vertex i) : ℝ) := by exact_mod_cast hd
    linarith

lemma room (N : ℕ) (hd : 0 < N/R.cost) :
    Fintype.card (Vertex (R.stage N) × Fin (6*R.n)) * 2^(k*6) ≤ N := by
  have hm := R.pos
  have hh := (padded_family_size (show 0 < 2*R.M*(N/R.cost) by positivity)).2
  rw [Fintype.card_prod,Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)) ?_
  calc
    _ = R.cost * (N/R.cost) := by unfold cost; ring
    _ ≤ _ := Nat.mul_div_le N _

/-- The same recipe works at every large order, for every numbering of
its local views into the available vertex slots. -/
theorem lower {a : ℝ} (ha : 1 ≤ a) (hk : 4*a ≤ k) (R : Recipe k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀, ∀ N : ℕ, N₀ ≤ N → Nonempty (R.Labels N) ∧
      ∀ H : R.Labels N, Bounded H.graph (k*6*(6*k)*2^(k*6)) ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ sdpRank (table H.graph a) ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcSD H.graph a ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcIndependentSet H.graph a := by
  have hm := R.pos
  have hn := R.hn
  have hP : 0 < R.cost := by
    have hx : 0 < ExpanderFamily.growth := Nat.zero_lt_of_lt growth_gt_one
    unfold cost; positivity
  obtain ⟨c,t,δ,hc,ht,_,hg,N₀,h₀⟩ := Local.parameters (k := k) (γ := 0) (β := 1/2)
    (κ := (2*(R.cost:ℝ))⁻¹) (by norm_num) (by positivity)
  refine ⟨c,hc,max N₀ R.cost,?_⟩
  intro N hN
  obtain ⟨hN,hPN⟩ := max_le_iff.mp hN
  let d := N/R.cost
  have hd : 0 < d := Nat.div_pos hPN hP
  have hdn : N ≤ 2*R.cost*d := by
    calc
      _ ≤ R.cost*(d+1) := (Nat.lt_mul_div_succ N hP).le
      _ ≤ R.cost*(d+d) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨hkd,get⟩ := h₀ N hN d ((inv_mul_le_iff₀ (by positivity)).mpr (by exact_mod_cast hdn))
  let i := R.stage N
  let : NeZero (6*R.n) := ⟨by positivity⟩
  let : NeZero R.M := ⟨hm.ne'⟩
  have hi := R.independent_at i d (padded_family_size (show 0 < 2*R.M*d by positivity)).1
  have hv : Fintype.card ((Vertex i × Fin (3*R.n)) ⊕ (Vertex i × Fin (3*R.n))) ≤
      Fintype.card (Vertex i × Fin (6*R.n)) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; exact le_of_eq (by ring)
  have hu := usage (parallel (R.F.graph i) R.M) R.localRows R.occ
  obtain ⟨hne,h⟩ := Stable.finite (R.group i) (R.array i) (width _ _ R.triple) hu
    (R.room N hd) hi hv ha hk ht hkd hg get
  refine ⟨hne,fun H => ?_⟩
  obtain ⟨hb,hr⟩ := h H
  obtain ⟨hs,hl⟩ := certificates H.graph a
  exact ⟨hb,hr,hr.trans hs,hr.trans (hs.trans hl)⟩
end Recipe

theorem explicit (a : ℝ) (ha : 1 ≤ a) : ∃ (k : ℕ) (R : Recipe k) (c : ℝ), 0 < c ∧
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → Nonempty (R.Labels N) ∧ ∀ H : R.Labels N,
      Bounded H.graph (k*6*(6*k)*2^(k*6)) ∧
      (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ sdpRank (table H.graph a) ∧
      (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcSD H.graph a ∧
      (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcIndependentSet H.graph a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4*a)
  obtain ⟨R⟩ := recipes (k := k) (by exact_mod_cast (show (0:ℝ) < k by linarith))
  exact ⟨k,R,Recipe.lower ha hk.le R⟩
end Stable.Tanner
