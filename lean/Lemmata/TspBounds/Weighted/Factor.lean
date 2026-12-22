module

public import Lemmata.TspBounds.Weighted.Selection
public import Lemmata.TspBounds.Weighted.Linked
public import Lemmata.TspBounds.Common.Factor

@[expose] public section

namespace Lemmata.TspBounds

/-! All switches are traversed by a single path in the chosen factor.
The cost of one switch with its external half edges is 43 + 30. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ} {w : Wiring (k+1) n}

def path6 (x : Bool) : Six := ![1,1,x.toNat,1,1,(!x).toNat]

def input (y : Clean w) := physical w (twist y.val)
def factorEdges (y : Clean w) : Edge k n → ℕ :=
  counts (fun i => path6 (L y.val i)) (chosen w y.val)

lemma factor_structure (y : Clean w) {f} (h : (input y).Stable (factorEdges y) f) :
    Coherent f := by
  apply coherent_of_arms h
  intro i
  change 0 < path6 (L y.val i) 0 ∧ 0 < path6 (L y.val i) 1 ∧ 0 < path6 (L y.val i) 3 ∧
    0 < path6 (L y.val i) 4 ∧ (0 < path6 (L y.val i) 2 ∨ 0 < path6 (L y.val i) 5)
  cases L y.val i <;> decide

lemma factor_degree (y : Clean w) (x : City (k+1) n) :
    (input y).deg (factorEdges y) x = 2 := by
  let t := lift (twist y.val)
  obtain ⟨⟨i,r⟩,rfl⟩ := (turn t).surjective x
  rw [input,physical_eq,deg_change, factorEdges,degree]
  change path6 (L y.val i) (r-1) + path6 (L y.val i) r +
    exterior (outsideRoad w (twist y.val)) (chosen w y.val) i r = 2
  rw [exterior_turn,chosen_pins,lr,Function.comp_apply]
  exact (by decide +kernel : ∀ a b j, path6 a (j-1) + path6 a j +
    profile a b (flip (a ^^ b) j) = 2) _ _ _

lemma inside_path (x) : inside (path6 x) = 43 := by
  rw [inside_eq]; cases x <;> rfl

lemma outside_path (x y) : outside (profile x y) = 2 := by
  rw [outside,sum_six]; cases x <;> cases y <;> rfl

lemma node_card (l n : ℕ) : Fintype.card (Node l n) = 2*(9*l*n) := by
  rw [Fintype.card_prod,Fintype.card_bool,switch_card]

lemma city_card (l n : ℕ) : Fintype.card (City l n) = 108*l*n := by
  rw [Fintype.card_prod,node_card,Fintype.card_fin]; ring

lemma chosen_count (y : Clean w) : (∑ e, chosen w y.val e) = Fintype.card (Node (k+1) n) := by
  have he := (wires w).sum_deg (chosen w y.val)
  have hc : (∑ i, outside (exterior (wires w) (chosen w y.val) i)) = 2*∑ e, chosen w y.val e := by
    rw [← he]
    conv => rhs; rw [Fintype.sum_prod_type]
    rfl
  simp only [exterior_eq,chosen_pins,outside_path,sum_const,card_univ,smul_eq_mul] at hc
  omega

theorem factor_price (y : Clean w) :
    prices (factorEdges y) fare = 2*73*(9*(k+1)*n) := by
  rw [factorEdges,prices_counts,chosen_count]
  simp only [inside_path,sum_const,card_univ,smul_eq_mul,node_card]
  ring

end TspWeighted
