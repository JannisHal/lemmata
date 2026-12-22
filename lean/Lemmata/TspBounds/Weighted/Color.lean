module

public import Lemmata.TspBounds.Weighted.Block

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Generating functions of one list and one colour before imposing the
triangle parities. The chain links at both loose ends are free. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

abbrev Word (l n : ℕ) := Cube (Row l n)

def lineMass (x : Cube (Level l)) :=
  ∑ u : Cube (Fin (l+1)), ∏ j : Fin l, weight (u j.castSucc) (u j.succ) (fun q => x (j,q))

def position (c : Color) (i : Fin n) (t : Level l) : Row l n := ((t.1,alloc c t.2),i)
def column (c : Color) (x : Word l n) (i : Fin n) : Cube (Level l) := x ∘ position c i

def colorMass (c : Color) (x : Word l n) := ∏ i, lineMass (column c x i)
def test (X : Level l → Vec) (x : Word l n) := ∏ r, X r.1 (x r)

lemma color_nn (c : Color) (x : Word l n) : 0 ≤ colorMass c x :=
  prod_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => weight_nn _ _ _

lemma line_sum (w : Bool → Bool → Cube Phase → ℝ) (M : Fin l → Mat) (X : Level l → Vec)
    (h : ∀ j a b, (∑ y : Cube Phase, w a b y * ∏ q, X (j,q) (y q)) = M j a b) :
    (∑ x : Cube (Level l), (∑ u : Cube (Fin (l+1)),
        ∏ j : Fin l, w (u j.castSucc) (u j.succ) (fun q => x (j,q))) * ∏ t, X t (x t)) =
      ∑ u, product M u := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  let f (j : Fin l) (y : Cube Phase) :=
    w (u j.castSucc) (u j.succ) y * ∏ q, X (j,q) (y q)
  calc
    _ = ∑ x : Cube (Level l), ∏ j, f j (fun q => x (j,q)) := by
      apply sum_congr rfl
      intro x _
      rw [Fintype.prod_prod_type (fun t => X t (x t))]
      exact (prod_mul_distrib (f := fun j => w (u j.castSucc) (u j.succ) (fun q => x (j,q)))
        (g := fun j => ∏ q, X (j,q) (x (j,q)))).symm
    _ = _ := by
      rw [split_sum f,product]
      exact prod_congr rfl fun j _ => h j _ _

lemma line_bound (X : Level l → Vec) (hx : ∀ t, UnitPair (X t)) :
    (∑ x : Cube (Level l), lineMass x * ∏ t, X t (x t)) ≤ 2*P^l := by
  let M := fun (j : Fin l) => kernel (fun q => X (j,q))
  exact (line_sum weight M X (fun j => sum_block (fun q => X (j,q)))).trans_le
    (chain_bound M (fun j => kernel_bound fun q => hx (j,q)))

def sites (l n : ℕ) (c : Color) : Fin n × Level l ≃ Row l n where
  toFun p := position c p.1 p.2
  invFun r := (r.2,r.1.1,(alloc c).symm r.1.2)
  left_inv p := by simp [position]
  right_inv r := by simp [position]

lemma color_bound (c : Color) (X : Level l → Vec) (hx : ∀ t, UnitPair (X t)) :
    (∑ x : Word l n, colorMass c x * test X x) ≤ (2*P^l)^n := by
  let e := sites l n c
  let Y (t : Level l) := X (t.1,alloc c t.2)
  let f (_ : Fin n) (y : Cube (Level l)) := lineMass y * ∏ t, Y t (y t)
  calc
    _ = ∑ x : Cube (Fin n × Level l), ∏ i, f i (fun t => x (i,t)) := by
      refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ ?_
      intro x
      rw [colorMass,test,← Equiv.prod_comp e (fun r => X r.1 (x r)),Fintype.prod_prod_type]
      simp only [f,prod_mul_distrib]
      rfl
    _ = ∏ i, ∑ y, f i y := split_sum f
    _ ≤ ∏ _i : Fin n, 2*P^l := by
      apply prod_le_prod₀
      · intro i _
        exact sum_nonneg fun y _ => mul_nonneg
          (sum_nonneg fun _ _ => prod_nonneg fun _ _ => weight_nn _ _ _)
          (prod_nonneg fun _ _ => (UnitPair.pos (hx _) _).le)
      · exact fun _ _ => line_bound Y (fun t => hx _)
    _ = _ := by simp

end TspWeighted
