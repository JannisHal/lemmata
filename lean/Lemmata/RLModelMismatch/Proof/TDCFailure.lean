module

public import Lemmata.RLModelMismatch.Proof.ODEExample
public import Lemmata.RLModelMismatch.Proof.Example
public import Lemmata.RLModelMismatch.Proof.Columns
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch
open Filter
open scoped RealInnerProductSpace Topology
open ProjectedFlow (clip clip_nearest Equilibrium equilibrium_gap)
noncomputable section

namespace NonlinearExample

/-- `true` selects linear GTD2 (115), `false` nonlinear TDC (126) in the
one-state model of `printed_updates`. Both have the same weight recursion. -/
def printedRun (gtd : Bool) (a b : ℕ → ℝ) (w₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,w₀)
  | n+1 =>
    let (t,w) := printedRun gtd a b w₀ n
    let d := 1/2 + t/2 - t
    (if gtd then t + a n * ((1 - 1/2 * 0 - 1) * (1*w))
     else clip (-2) 2 (t + a n * (d * 1 - 1/2 * 1 - 1/2 * 0 * (1*w) - 0)),
     w + b n * (d-w))

/-- Uniform failure to approach equilibria for the two missing-factor formulas,
independently of the fast initial weight, even with no uncertainty. -/
theorem printed_failure (gtd : Bool) (a b : ℕ → ℝ) (w₀ : ℝ) : (
    let J := fun t : ℝ => (t - (1/2 + t/2))^2
    (∀ n, (printedRun gtd a b w₀ n).1 = 0) ∧
    ∃ ε > 0, ∀ n t, Equilibrium (-2) 2 J t → ε ≤ |t - (printedRun gtd a b w₀ n).1|) := by
  intro J
  have he (n) : (printedRun gtd a b w₀ n).1 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => cases gtd <;> norm_num [printedRun,ih,clip]
  have hc : ContDiff ℝ 1 J := by unfold J; fun_prop
  obtain ⟨ε,hε,ht⟩ := equilibrium_gap (show (0:ℝ) ∈ Set.Ioo (-2) 2 from ⟨by norm_num, by norm_num⟩)
    hc.continuous_deriv_one.continuousAt (by rw [show deriv J 0 = _ from (printed_updates 0).2.2.deriv]; norm_num)
  exact ⟨he,ε,hε,fun n t h => by rw [he]; exact ht t h⟩

end NonlinearExample

namespace TDCExample
open SignedExample (two)

def U : RowSet (Fin 2) where
  carrier := (fun z : ℝ => two z (-z)) '' Set.Icc 0 (1/2)
  nonempty := ⟨_,0,⟨le_rfl,by norm_num⟩,rfl⟩
  compact := isCompact_Icc.image (continuous_pi fun i => by
    by_cases h : i = 0 <;> simp [two,h] <;> fun_prop)

/-- The evaluated action goes to state one. The exploration action draws uniformly. -/
def model : Simulator (Fin 2) Bool where
  discount := 1/4
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two (1/2) 0 i.1
  nominal := fun i => if i.2 then fun _ => 1/2 else two 0 1
  nominal_prob := by
    rintro ⟨s,a⟩
    constructor
    · intro j; cases a <;> fin_cases j <;> norm_num [two]
    · cases a <;> norm_num [Fin.sum_univ_two,two]

def exact : Uncertainty model where
  trueOffsets := fun _ => U
  proxyOffsets := fun _ => U
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    rintro ⟨s,a⟩ _ ⟨u,⟨hl,hu⟩,rfl⟩
    constructor
    · intro j; cases a <;> fin_cases j <;> norm_num [model,two] <;> linarith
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
def val (t : ℝ) := two t 0
def φ := two 1 0

def K : Submodule ℝ (StateValues (Fin 2)) := (LinearMap.proj 1).ker

def target (t : ℝ) := model.bellmanPolicy exact.proxyOffsets π (val t)
def loss (t : ℝ) := ref.wNorm (val t - ref.project K (target t)) ^ 2

/-- The two actions share a single convex compact uncertainty set with zero
mismatch; the reference weights satisfy domination for every policy. -/
theorem assumptions : Convex ℝ U.carrier ∧ exact.beta = 0 ∧
    (∀ σ, ref.Dominates exact σ (1/2)) ∧ (∑ i, ref.weight i * φ i ^ 2) = 1/2 ∧
    (∀ x, x ∈ K ↔ ∃ t, x = val t) ∧ (∀ t, val t = t • φ) := by
  refine ⟨?_, exact.beta_zero_iff.mpr (fun _ => rfl), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb he
    refine ⟨_,convex_Icc (0:ℝ) (1/2) hu hv ha hb he,?_⟩
    funext j; fin_cases j <;> simp [two]
    ring
  · rintro σ s _ ⟨u,⟨hl,hu⟩,rfl⟩ j
    cases h : σ s <;> fin_cases j <;> norm_num [model,ref,two,h] <;> linarith
  · norm_num [φ,ref,two,Fin.sum_univ_two]
  · intro x
    change x 1 = 0 ↔ _
    constructor
    · intro h; exact ⟨x 0, by funext i; fin_cases i <;> simp [val,two,h]⟩
    · rintro ⟨t,rfl⟩; simp [val,two]
  · intro t; funext i; fin_cases i <;> simp [val,two,φ]

lemma support {t : ℝ} (ht : 0 ≤ t) : U.support (val t) = 1/2 * t := by
  apply le_antisymm
  · apply U.support_le
    rintro _ ⟨u,⟨_,hu⟩,rfl⟩
    simpa [rowDot,val,two,Fin.sum_univ_two] using mul_le_mul_of_nonneg_right hu ht
  · have h := U.dot_le_support (val t) (p := two (1/2) (-(1/2)))
      ⟨1/2,⟨by norm_num,le_rfl⟩,rfl⟩
    simpa [rowDot,val,two,Fin.sum_univ_two] using h

lemma projection (x : StateValues (Fin 2)) : ref.project K x = val (x 0) := by
  have hp : (K.map ref.scale.toLinearMap).starProjection (ref.scale x) = ref.scale (val (x 0)) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact ⟨val (x 0),show val (x 0) 1 = 0 from by simp [val,two],rfl⟩
    · rintro _ ⟨y,hy,rfl⟩
      change y 1 = 0 at hy
      change ⟪ref.scale x - ref.scale (val (x 0)), ref.scale y⟫ = 0
      rw [← map_sub, ref.scale_inner]
      simp [Fin.sum_univ_two,val,two,hy]
  rw [RL.Weights.project, hp, LinearEquiv.symm_apply_apply]

/-- On the positive half-line the support is smooth and the actual projected
Bellman loss is a single quadratic. -/
theorem loss_formula {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => U.support (val s)) (1/2) t ∧
    loss t = (1/2 - 7*t/8)^2 / 2 ∧ HasDerivAt loss (49/64 * (t - 4/7)) t := by
  have he (s : ℝ) (hs : 0 < s) : loss s = (1/2 - 7*s/8)^2 / 2 := by
    have hb : target s 0 = 1/2 + s/8 := by
      rw [target, Simulator.bellmanPolicy, Simulator.bellmanRows_apply]
      rw [show exact.proxyOffsets (0,π 0) = U by rfl, support hs.le]
      norm_num [π,model,rowDot,val,two,Fin.sum_univ_two]
      ring
    rw [loss, projection, hb, ref.wNorm_sq]
    norm_num [val,two,ref,Fin.sum_univ_two]; ring
  refine ⟨?_,he t ht,?_⟩
  · have h := (hasDerivAt_id' t).const_mul (1/2 : ℝ)
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs using support hs.le
  · have h := (((((hasDerivAt_id' t).const_mul 7).div_const 8).const_sub (1/2)).pow 2).div_const 2
    convert h.congr_of_eventuallyEq (f₁ := loss) (by
      filter_upwards [lt_mem_nhds ht] with s hs using he s hs) using 1
    ring

/-- The only equilibrium on the projection interval is the unique zero of the
true projected loss. This calculation includes the two boundary points. -/
theorem equilibrium_iff (t : ℝ) : Equilibrium (1/4) (5/4) loss t ↔ t = 4/7 := by
  have hp : (1/4:ℝ) ≤ 5/4 := by norm_num
  have ht : (4/7:ℝ) ∈ Set.Icc (1/4) (5/4) := ⟨by norm_num,by norm_num⟩
  constructor
  · rintro ⟨hx,d,hd,he⟩
    have hb := ((projected_stationary (convex_Icc _ _) (clip_nearest hp) hx _).mp he) _ ht
    have he' := hd.unique (loss_formula (show 0 < t from (by norm_num : (0:ℝ) < 1/4).trans_le hx.1)).2.2
    change (4/7 - t) * (-d/2) ≤ 0 at hb
    rw [he'] at hb
    nlinarith [sq_nonneg (4/7-t)]
  · rintro rfl
    refine ⟨ht,_,(loss_formula (by norm_num : (0:ℝ) < 4/7)).2.2,?_⟩
    apply (projected_stationary (convex_Icc _ _) (clip_nearest hp) ht _).mpr
    simp

/-- Equation (108) in Section 4.2.1 omits the discount on the offset support.
The evaluated action has deterministic successor 1. -/
def displayedTD (t : ℝ) (i : Fin 2) :=
  model.cost (i,π i) + model.discount * val t 1 + U.support (val t) - val t i

def run (a b : ℕ → ℝ) (X : ℕ → Fin 2) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 =>
    let (t,w) := run a b X n
    let d := displayedTD t (X n)
    let f := φ (X n)
    let μ := deriv (fun s => U.support (val s)) t
    (t + a n * d * f - model.discount * a n * (φ 1 + μ) * (f * w), w + b n * (d - f*w) * f)

/-- Equation (116) with the *locally printed* TD error stays at distance 3/7
from every equilibrium. This does not apply to the discounted error of (48). -/
theorem tdc_failure (a b : ℕ → ℝ) :
    loss 1 = 9/128 ∧ loss (4/7) = 0 ∧ (∀ i, model.nominal (i,π i) = two 0 1) ∧
    ∀ X n, run a b X n = (1,0) ∧
      ∀ t, Equilibrium (1/4) (5/4) loss t → |t - (run a b X n).1| = 3/7 := by
  refine ⟨by rw [(loss_formula zero_lt_one).2.1]; norm_num,
    by rw [(loss_formula (by norm_num : (0:ℝ) < 4/7)).2.1]; norm_num,
    fun _ => rfl,fun X n => ?_⟩
  have he : run a b X n = (1,0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hs : U.support (val 1) = 1/2 := by rw [support zero_le_one,mul_one]
      rw [run,ih]
      generalize X n = i
      have hz : U.support (two 1 0) = 1/2 := hs
      fin_cases i <;> norm_num [displayedTD,hz,model,φ,two,val]
  rw [he]
  refine ⟨rfl,fun t ht => ?_⟩
  rw [(equilibrium_iff t).mp ht]; norm_num

end TDCExample
end
end Lemmata.RLModelMismatch
