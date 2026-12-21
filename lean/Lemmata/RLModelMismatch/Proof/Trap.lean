module

public import Lemmata.RLModelMismatch.Proof.ScalarEscape
public import Lemmata.RLModelMismatch.Proof.LinearTD
public import Lemmata.RLModelMismatch.Proof.Example
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.Trap
open Lemmata.RL ProjectedFlow Filter
open SignedExample (two)
open scoped Topology RealInnerProductSpace
noncomputable section

/-- The proxy is common to all rows; the true set intersects it with the probability constraints. -/
def offsets (a : ℝ) (ha : 0 ≤ a) : RowSet (Fin 2) where
  carrier := (fun z : ℝ => two z (-z)) '' Set.Icc 0 a
  nonempty := ⟨_,0,⟨le_rfl,ha⟩,rfl⟩
  compact := isCompact_Icc.image (continuous_pi fun i => by
    by_cases h : i = 0 <;> simp [two,h] <;> fun_prop)

def U := offsets 2 (by norm_num)

def model : Simulator (Fin 2) Bool where
  discount := 1/2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two 9 0 i.1
  nominal := fun i => if i.2 then fun _ => 1/2 else two 0 1
  nominal_prob := by
    rintro ⟨s,a⟩
    constructor
    · intro j; cases a <;> fin_cases j <;> norm_num [two]
    · cases a <;> norm_num [Fin.sum_univ_two,two]

def confidence : Uncertainty model where
  trueOffsets := fun i => offsets (if i.2 then 1/2 else 1) (by split <;> norm_num)
  proxyOffsets := fun _ => U
  true_subset_proxy := by
    rintro ⟨i,a⟩ _ ⟨z,⟨hl,hu⟩,rfl⟩
    exact ⟨z,⟨hl,hu.trans (by cases a <;> norm_num)⟩,rfl⟩
  true_prob := by
    rintro ⟨i,a⟩ _ ⟨z,⟨hl,hu⟩,rfl⟩
    constructor
    · intro j; cases a <;> fin_cases j <;> norm_num [model,two] at * <;> linarith
    · cases a <;> norm_num [model,two,Fin.sum_univ_two]
      ring

def ref : Exploration (Fin 2) where
  kernel := fun i => model.nominal (i,true)
  prob := fun i => model.nominal_prob (i,true)
  weight := fun _ => 1/2
  pos := fun _ => by norm_num
  total := by norm_num [Fin.sum_univ_two]
  stationary := fun _ => by norm_num [model,Fin.sum_univ_two]

def π : Fin 2 → Bool := fun _ => false

/-- The proxy is a fixed offset segment. The evaluated transition is deterministic;
the other action realizes the uniform reference law. -/
theorem data : (∀ i, model.nominal (i,π i) = two 0 1 ∧ ref.weight i = 1/2 ∧
    ∀ j, ref.kernel i j = 1/2) ∧ ∀ i w, w ∈ (confidence.trueOffsets i).carrier ↔
      w ∈ U.carrier ∧ IsProbabilityRow (model.nominal i + w) := by
  refine ⟨fun _ => ⟨rfl,rfl,fun _ => rfl⟩,fun i w => ⟨fun hw =>
    ⟨confidence.true_subset_proxy i hw,confidence.true_prob i w hw⟩,?_⟩⟩
  rintro ⟨⟨z,⟨hl,_⟩,rfl⟩,hp⟩
  refine ⟨z,⟨hl,?_⟩,rfl⟩
  have h := hp.1 1
  cases i with
  | mk s a => cases a <;> norm_num [model,two] at h ⊢ <;> linarith

def val (θ : ℝ) := two (3 + (θ-4)) (2 - (θ-4)^2)
def φ (θ : ℝ) := two 1 (-2*(θ-4))
def H := two 0 (-2)
def support (θ : ℝ) := U.support (val θ)

theorem support_formula (θ : ℝ) : support θ = 2 * (1 + (θ-4) + (θ-4)^2) := by
  apply le_antisymm
  · apply U.support_le
    rintro _ ⟨z,⟨_,hu⟩,rfl⟩
    have hp : 0 ≤ 1 + (θ-4) + (θ-4)^2 := by nlinarith [sq_nonneg ((θ-4)+1/2)]
    norm_num [rowDot,two,val,Fin.sum_univ_two]
    linarith only [mul_le_mul_of_nonneg_right hu hp]
  · have h := U.dot_le_support (val θ) (p := two 2 (-2)) ⟨2,⟨by norm_num,le_rfl⟩,rfl⟩
    unfold support; apply le_trans _ h; norm_num [rowDot,two,val,Fin.sum_univ_two]; linarith

def D (t : ℝ) := 1 + 4*t^2

def F (t : ℝ) := 8 - 3/2*t^2 - 3*t^3

def gram (θ : ℝ) := ∑ i, ref.weight i * φ θ i ^ 2

def μ (θ : ℝ) := 2 * (1 + 2*(θ-4))

/-- Smooth values, common smooth support, uniformly positive Gram and a globally Lipschitz
feature column. The signed maximizing row never changes. -/
theorem regular : Convex ℝ U.carrier ∧ ContDiff ℝ 2 support ∧
    (∀ θ, HasDerivAt support (μ θ) θ ∧ gram θ = D (θ-4) / 2 ∧ 1/2 ≤ gram θ ∧
      ∀ i, HasDerivAt (fun x => val x i) (φ θ i) θ ∧ HasDerivAt (fun x => φ x i) (H i) θ) ∧
    ∀ x y, Real.sqrt (∑ i, (φ x i - φ y i)^2) = 2 * |x-y| := by
  refine ⟨?_,?_,fun θ => ?_,fun x y => ?_⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb he
    refine ⟨_,convex_Icc (0:ℝ) 2 hu hv ha hb he,?_⟩
    funext j; fin_cases j <;> simp [two]
    ring
  · rw [show support = _ from funext support_formula]; fun_prop
  · have he : gram θ = D (θ-4) / 2 := by norm_num [gram,D,ref,φ,two,Fin.sum_univ_two]; ring
    have ht := (hasDerivAt_id' θ).sub_const 4
    refine ⟨?_,he,by rw [he]; unfold D; nlinarith [sq_nonneg (θ-4)],fun i => ?_⟩
    · rw [show support = _ from funext support_formula]
      convert (((ht.const_add 1).add (ht.pow 2)).const_mul 2) using 1
      unfold μ; ring
    · fin_cases i <;> norm_num [val,φ,H,two]
      · exact ⟨hasDerivAt_id' _,hasDerivAt_const _ _⟩
      · constructor
        · convert (ht.pow 2).const_sub (2:ℝ) using 1; ring
        · simpa using ht.const_mul (-2:ℝ)
  · norm_num [φ,two,Fin.sum_univ_two,Real.sqrt_sq_eq_abs]
    rw [show -(2 * (x-4)) + 2 * (y-4) = -2 * (x-y) by ring,abs_mul]; norm_num

def td (θ : ℝ) (i : Fin 2) := Exploration.tdError confidence π (val θ) (i,1)

theorem td_formula (θ : ℝ) : td θ = two (8 + (θ-4)^2/2) ((θ-4) + 3/2*(θ-4)^2) ∧
    model.bellmanPolicy confidence.proxyOffsets π (val θ) - val θ = td θ := by
  have hs (i) : (confidence.proxyOffsets (i,π i)).support (val θ) = 2 * (1 + (θ-4) + (θ-4)^2) :=
    support_formula θ
  constructor
  · funext i; simp only [td,Exploration.tdError,hs]; fin_cases i <;> norm_num [val,model,two] <;> ring
  · funext i; rw [Pi.sub_apply,Simulator.bellmanPolicy,Simulator.bellmanRows_apply]
    simp [td,Exploration.tdError,π,model,two,rowDot,Fin.sum_univ_two,add_comm]

def loss (θ : ℝ) := ref.wNorm (ref.project (features (φ θ)).range (td θ)) ^ 2

/-- A direct calculation with the weighted orthogonal projector, not the literal loss (119). -/
theorem loss_formula (θ : ℝ) : (
    let t := θ-4
    let b := ∑ i, ref.weight i * td θ i * φ θ i
    b = F t / 2 ∧ loss θ = b^2 / gram θ ∧ loss θ = F t ^ 2 / (2 * D t)) := by
  intro t b
  let w := F t / D t
  let Φ := features (φ θ)
  let K := Φ.range
  have hd : 0 < D t := by unfold D; positivity
  have hb : b = F t / 2 := by
    unfold b; rw [(td_formula θ).1]; norm_num [ref,Fin.sum_univ_two,two,φ,t,F]; ring
  have hv (x : ℝ) (i) : Φ x i = x * φ θ i := rfl
  have hp : ref.project K (td θ) = Φ w := by
    have he : (K.map ref.scale.toLinearMap).starProjection (ref.scale (td θ)) = ref.scale (Φ w) := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact ⟨Φ w,⟨w,rfl⟩,rfl⟩
      · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
        change ⟪ref.scale (td θ) - ref.scale (Φ w),ref.scale (Φ x)⟫ = 0
        rw [← map_sub,ref.scale_inner]
        calc
          _ = x * (b - w * gram θ) := by
            unfold b gram; rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; rw [Pi.sub_apply,hv,hv]; ring
          _ = 0 := by rw [hb,show gram θ = D t / 2 from (regular.2.2.1 θ).2.1]; unfold w; field_simp; ring
    rw [RL.Weights.project,he,LinearEquiv.symm_apply_apply]
  have he : loss θ = w^2 * gram θ := by
    change ref.wNorm (ref.project K (td θ)) ^ 2 = _
    rw [hp,ref.wNorm_sq]; unfold gram; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [hv]; ring
  refine ⟨hb,?_⟩
  rw [he,hb,show gram θ = D t / 2 from (regular.2.2.1 θ).2.1]
  unfold w; constructor <;> field_simp

end
end Lemmata.RLModelMismatch.Trap
