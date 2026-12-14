module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Select

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Three precision choices, on the same core and with the same owners. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k r n q Q : ℕ} [NeZero k] {τ σ u η : ℝ} {f : Finset V → ℝ}

abbrev Tier := Option Bool

def tiers {α : Type} (a b c : α) : Tier → α
  | none => a
  | some true => b
  | some false => c

lemma tier_sum (f : Tier → ℝ) :
    (∑ t, f t) = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option,Fintype.sum_bool]

def prices (k Q : ℕ) (u : ℝ) :=
  tiers (LinearLayer.budget k) (highPrice Q (fine k)) (highPrice Q u)

def scales (q Q : ℕ) := tiers (base q) (base Q) (base Q)
def weights (k : ℕ) (σ u : ℝ) :=
  tiers (20480*k*σ) (288*(1/u)) 1

def lists (n k : ℕ) (τ σ u : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  tiers (thin k τ F f) (top n k σ (fine k) F f) (top n k σ u F f)

def combined (n k : ℕ) (τ σ : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  thin k τ F f ∪ top n k σ (fine k) F f

def wallPrice (k : ℕ) := ((k:ℝ)+3)*(2*LinearLayer.budget k)

omit [NeZero k] in
lemma weights_nn (k : ℕ) (hs : 0 ≤ σ) (hu : 0 ≤ u) (t : Tier) :
    0 ≤ weights k σ u t := by
  rcases t with _ | (_|_) <;> simp only [weights,tiers] <;> positivity

omit [NeZero k] in
lemma lists_owned (hu : u ≤ fine k) (t : Tier) :
    lists n k τ σ u F f t ⊆ combined n k τ σ F f := by
  rcases t with _ | (_|_)
  · exact subset_union_left
  · exact (top_subset hu).trans subset_union_right
  · exact subset_union_right

lemma wide_bill (G : Finset V) (hq : 0 < q)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1)
    (hτ : (2:ℝ)^(4*k) * (1/4)^q ≤ τ) :
    bill (wide k τ G f) (radius q k) ≤ 2 * LinearLayer.budget k := by
  have hp := radius_pos hq k
  rw [two_mul]
  refine (bill_union _ _ hp.le).trans (add_le_add ?_
    (extra_bill G _ hq (width_pos k) (width_le k) hf hf' hτ))
  refine le_trans ?_ (extra_bill G (fine k) hq zero_lt_one le_rfl hf hf' hτ)
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ hp.le (radius_base hq k) _

lemma wall_bill (n : ℕ) (G : Finset V) (hq : 0 < q)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1)
    (hτ : (2:ℝ)^(4*k) * (1/4)^q ≤ τ) :
    bill (wall n k τ G f) (radius q k) ≤ wallPrice k := by
  have hp := radius_pos hq k
  have hc := clip_chain n hf
  refine (bill_union _ _ hp.le).trans (le_trans (add_le_add (wide_bill G hq hf hf' hτ)
    ((bill_bi _ _ hp.le).trans
      (sum_le_sum (fun t _ => wide_bill G hq (hc.nn t) (hc.cap t) hτ)))) ?_)
  rw [sum_const,nsmul_eq_mul,card_range,wallPrice]
  push_cast
  exact le_of_eq (by ring)

structure Parameters (k s K q Q : ℕ) (τ σ u η : ℝ) : Prop where
  qp : 0 < q
  cutoff : (2:ℝ)^(4*k) * (1/4)^q ≤ τ
  high : Floors Q (k+1) σ
  tsmall : τ ≤ σ
  coarse : 1 ≤ u
  upper : u ≤ LinearLayer.fine k
  small : 3 ≤ s * base q
  small' : 3 ≤ s * base Q
  fit : 4*(k:ℝ) ≤ s*radius q k
  ep : 0 ≤ η
  both : cost (LinearLayer.budget k) (base q) s 2 2 +
    cost (highPrice Q (LinearLayer.fine k)) (base Q) s 2 2 ≤ K*η
  given : (2*LinearLayer.budget k/base q + highPrice Q (LinearLayer.fine k)/(base Q)^2) / (s:ℝ)^2 ≤ η

omit [NeZero k] in
lemma Parameters.low (p : Parameters k s K q Q τ σ u η) : 0 ≤ τ :=
  le_trans (by positivity) p.cutoff

lemma Parameters.entry (h : Parameters k s K q Q τ σ u η) (n : ℕ) (F : Finset V)
    (hf : ∀ X, 0 ≤ f X) (hf' : ∀ X, f X ≤ 1) (t : Tier) :
    bill (lists n k τ σ u F f t) (scales q Q t) ≤ prices k Q u t := by
  rcases t with _ | (_|_)
  · exact extra_bill F (fine k) h.qp zero_lt_one le_rfl hf hf' h.cutoff
  · exact (clip_chain n hf).high_bill h.high F _ (zero_le_one.trans h.coarse)
  · exact (clip_chain n hf).high_bill h.high F _ (zero_le_one.trans (fine_one k))

lemma Parameters.bounds (h : Parameters k F.card K q Q τ σ u η)
    [Nonempty ↥F] (n : ℕ) (f : Fin r → Finset V → ℝ) (hf : ∀ j X, 0 ≤ f j X)
    (hf' : ∀ j X, f j X ≤ 1) :
    Bounds F k K (fun j => lists n k τ σ u F (f j))
      (fun j => combined n k τ σ F (f j)) (fun j => wall n k τ F (f j))
      (weights k σ u) (prices k Q u) (scales q Q) (wallPrice k) (radius q k) η := by
  have hq := base_pos h.qp
  have hQ := base_pos h.high.order
  refine ⟨?_,weights_nn k h.high.pos.le (zero_le_one.trans h.coarse),h.ep,
    radius_pos h.qp k,(radius_base h.qp k).trans (base_le h.qp),?_,h.fit,
    fun j => h.entry n F (hf j) (hf' j),
    fun j => wall_bill n F h.qp (hf j) (hf' j) h.cutoff,fun _ => lists_owned h.upper,?_⟩
  · rintro (_|(_|_))
    · exact hq
    · exact hQ
    · exact hQ
  · rintro (_|(_|_))
    · exact h.small
    · exact h.small'
    · exact h.small'
  · intro j
    exact rates_of_counts (h.entry n F (hf j) (hf' j) none)
      (h.entry n F (hf j) (hf' j) (some true)) hq hQ h.small h.small'
      (fun z => partners_extra F z h.qp (fine_one k) (hf j) (hf' j) h.cutoff)
      h.ep h.both h.given

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
