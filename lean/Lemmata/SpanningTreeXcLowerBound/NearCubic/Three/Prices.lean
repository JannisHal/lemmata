module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Ambient

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Prices of all three choices. The same strong pair list suffices
for both of the higher choices, independently of the final precision. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}
variable {q Q r : ℕ} {η : ℝ}

def charges (Q : ℕ) (R : ℝ) :=
  tiers (price R) (highPrice Q R) (highPrice Q R)

def lists (n m : ℕ) (τ σ R : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  tiers (chart m τ R F f) (top n m σ R F f) (top n m σ R F f)

def nearLists (n m : ℕ) (τ σ u : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  tiers (chart m τ (fine m) F f) (top n m σ (fine m) F f) (top n m σ u F f)

def combined (n m : ℕ) (τ σ R : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  chart m τ R F f ∪ top n m σ R F f

lemma lists_owned (l : Tier) : lists n m τ σ R F f l ⊆ combined n m τ σ R F f := by
  rcases l with _ | (_|_)
  · exact subset_union_left
  · exact subset_union_right
  · exact subset_union_right

lemma price_nn (R : ℝ) : 0 ≤ price R := by unfold price rate; positivity

structure Parameters (m s K q Q : ℕ) (μ τ σ R u η : ℝ) : Prop where
  qp : 0 < q
  cutoff : (1/4:ℝ)^q ≤ μ
  high : Floors Q (m+1) σ
  mt : μ ≤ τ
  ts : τ ≤ σ
  coarse : 1 ≤ u
  upper : u ≤ LinearLayer.fine m
  ratio : 1 ≤ R
  ratio_up : R ≤ LinearLayer.fine m
  small : 6 ≤ s * base q
  small' : 6 ≤ s * base Q
  fit : (m:ℝ) ≤ s*radius q m
  energy : 2*(m:ℝ)^2 ≤ s*base q
  ep : 0 ≤ η
  both : cost (price R) (base q) s 2 2 +
    cost (highPrice Q R) (base Q) s 2 2 ≤ K*η
  given : (2*price R/base q + highPrice Q R/(base Q)^2) / (s:ℝ)^2 ≤ η

lemma Parameters.mp (h : Parameters m s K q Q μ τ σ R u η) : 0 < μ :=
  lt_of_lt_of_le (by positivity) h.cutoff

lemma Parameters.entry (h : Parameters m s K q Q μ τ σ R u η) (n : ℕ) (F : Finset V)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1) (l : Tier) :
    bill (lists n m τ σ R F f l) (scales q Q l) ≤ charges Q R l := by
  rcases l with _ | (_|_)
  · exact extra_bill F _ h.qp zero_lt_one le_rfl hf hf' (ThreeLog.cutoff m (h.cutoff.trans h.mt))
  · exact (clip_chain n hf).high_bill h.high F _ (zero_le_one.trans h.ratio)
  · exact (clip_chain n hf).high_bill h.high F _ (zero_le_one.trans h.ratio)

lemma Parameters.deep [NeZero m] (h : Parameters m s K q Q μ τ σ R u η) (n : ℕ) (F : Finset V)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1) (l : Tier) :
    bill (nearLists n m τ σ u F f l) (scales q Q l) ≤ prices m Q u l := by
  rcases l with _ | (_|_)
  · exact extra_bill F _ h.qp zero_lt_one le_rfl hf hf' (ThreeLog.cutoff m (h.cutoff.trans h.mt))
  · exact (clip_chain n hf).high_bill h.high F _ (zero_le_one.trans h.coarse)
  · exact (clip_chain n hf).high_bill h.high F _ (zero_le_one.trans (fine_one m))

theorem Parameters.bounds [NeZero k] [Nonempty ↥F]
    (h : Parameters (arity k t) F.card K q Q μ τ σ R u η)
    (n : ℕ) (f : Fin r → Finset V → ℝ) (hf : ∀ j X, 0 ≤ f j X)
    (hf' : ∀ j X, f j X ≤ 1) :
    Bounds F k t K (fun j => ambient n μ τ (f j))
      (fun j => lists n (arity k t) τ σ R F (f j))
      (fun j => nearLists n (arity k t) τ σ u F (f j))
      (fun j => combined n (arity k t) τ σ R F (f j))
      (weights (arity k t) σ u) (charges Q R) (prices (arity k t) Q u) (scales q Q)
      (ambientFee (arity k t) F.card q μ τ) η := by
  have hq := base_pos h.qp
  have hQ := base_pos h.high.order
  refine ⟨?_,weights_nn _ h.high.pos.le (zero_le_one.trans h.coarse),?_,h.ep,?_,
    fun j => h.entry n F (hf j) (hf' j),fun j => h.deep n F (hf j) (hf' j),
    fun j => ambient_prob n h.qp (hf j) (hf' j) h.cutoff (h.mp.trans_le h.mt) h.energy h.fit,
    fun _ => lists_owned,?_⟩
  · rintro (_|(_|_))
    · exact hq
    · exact hQ
    · exact hQ
  · rintro (_|(_|_))
    · exact price_nn _
    · exact highPrice_nn _ _
    · exact highPrice_nn _ _
  · rintro (_|(_|_))
    · exact h.small
    · exact h.small'
    · exact h.small'
  · intro j
    exact rates_of_counts (h.entry n F (hf j) (hf' j) none)
      (h.entry n F (hf j) (hf' j) (some true)) hq hQ (le_trans (by norm_num) h.small)
      (le_trans (by norm_num) h.small')
      (fun z => partners_extra F z h.qp h.ratio (hf j) (hf' j)
        (ThreeLog.cutoff _ (h.cutoff.trans h.mt))) h.ep h.both h.given

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
