module

public import Lemmata.BoundedIndependence.LPPCP.Family

/-! Corollaries 2 and 3 stated directly in terms of common LP inequalities. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP
variable {X Y : Type} {m n : ℕ} {η δ ρ a : ℝ}

/-- Lower bound on the number of inequalities of every common formulation. -/
def Requires (S : X → Y → ℝ) (H : ℝ) : Prop :=
  ∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module ℝ V],
    Formulation S I V → H ≤ Fintype.card I

/-- Nonnegativity suffices for feasibility of the formulation model: take the
simplex on the columns. Thus `Requires` below is not vacuous. -/
theorem simplex [Fintype Y] {S : X → Y → ℝ} (hs : ∀ x y, 0 ≤ S x y) :
    Nonempty (Formulation S Y (Y → ℝ)) := by
  classical
  refine ⟨{ height := ∑ i, LinearMap.proj i
            ineq := fun i => LinearMap.proj i
            obj := fun x => ∑ i, S x i • LinearMap.proj i
            point := fun y => Pi.single y 1
            normalized := fun y => by simp [LinearMap.sum_apply,Pi.single_apply]
            feasible := fun i y => by simp [Pi.single_apply]; split <;> simp
            realize := fun x y => by simp [LinearMap.sum_apply,Pi.single_apply,mul_ite]
            valid := ?_ }⟩
  intro x z _ hz
  rw [LinearMap.sum_apply]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hs x i) (hz i)

theorem RankLB.requires [Fintype Y] [Nonempty Y] {S : X → Y → ℝ} {R H : ℝ}
    (hr : RankLB S R) (h : H + 1 ≤ R) : Requires S H := by
  intro I V _ _ _ P; linarith only [P.size hr,h]

lemma absorb_one {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, exp (c/2*(m:ℝ)^r) + 1 ≤ exp (c*(m:ℝ)^r) := by
  have ht := Tendsto.const_mul_atTop (half_pos hc) ((tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with m hm
  change 1 ≤ c/2*(m:ℝ)^r at hm
  conv_rhs => rw [show c*(m:ℝ)^r = c/2*(m:ℝ)^r + c/2*(m:ℝ)^r by ring, exp_add]
  nlinarith [add_one_le_exp (c/2*(m:ℝ)^r)]

/-- Polynomial losses are negligible against a stretched exponential. Both the
amplifier and the explicit matroid rates use this elementary growth estimate. -/
lemma exponential_absorbs {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, exp (c/2*(m:ℝ)^r) + C*(m:ℝ)^3 ≤ exp (c*(m:ℝ)^r) := by
  have ht := Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := (isLittleO_log_rpow_atTop hr).bound (show 0 < c/12 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (4*log C)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl] with m hm h₁ h₂ h₃
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by positivity
  change 2 ≤ c*(m:ℝ)^r at h₁
  change 4*log C ≤ c*(m:ℝ)^r at h₂
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hm'), abs_of_nonneg (rpow_nonneg hp.le r)] at h₃
  have he : C*(m:ℝ)^3 ≤ exp (c/2*(m:ℝ)^r) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul hC.ne' (by positivity),log_pow]
    push_cast; linarith
  have he' : 2 ≤ exp (c/2*(m:ℝ)^r) := by linarith [add_one_le_exp (c/2*(m:ℝ)^r)]
  conv_rhs => rw [show c*(m:ℝ)^r = c/2*(m:ℝ)^r + c/2*(m:ℝ)^r by ring, exp_add]
  nlinarith only [he, mul_le_mul_of_nonneg_right he' (exp_pos (c/2*(m:ℝ)^r)).le]

lemma normalized_rank {A : System n m} {b : Cube m} {s D : ℝ} (hm : 0 < m)
    (h : RankLB (raw A b s) D) : RankLB (slack (rhs A b) (eval A) (s/m)) D := by
  intro r hr
  have he : raw A b s = fun x y => (m:ℝ) * slack (rhs A b) (eval A) (s/m) x y := by
    funext x y; rw [slack,dist_coset, ← sub_div, raw]; field_simp
  apply h r; rw [he]; exact hr.scale (by positivity)

/-- The input rows have one common optimum, witnessed in every row. -/
lemma Minimum.normalized {A : System n m} {b : Cube m} {d : ℝ} (hd : Minimum A b d)
    (hm : 0 < m) (x : Cube n) :
    (∀ y, d/m ≤ dist (rhs A b x) (eval A y) / m) ∧
      ∃ y, dist (rhs A b x) (eval A y) / m = d/m := by
  obtain ⟨hl,y,he⟩ := hd.translate x
  exact ⟨fun z => div_le_div_of_nonneg_right (hl z) (by positivity),y,congrArg (· / (m:ℝ)) he⟩

/-- A single sequence of regular hosts and distant cosets, chosen *before* all
shift and power parameters. Every coset with nonnegative raw slack and a large
enough shift is covered, with one constant for each pair `(γ,a)`. -/
theorem uniform_host (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ (L : ℕ) (A : ∀ n : ℕ, System (3*n) (n*L)) (b : ∀ n : ℕ, Cube (n*L)) (d : ℕ → ℝ),
      1 ≤ L ∧ (∀ᶠ n in atTop, Regular3Xor (A n) L ∧ Minimum (A n) (b n) (d n) ∧ δ*(n*L:ℕ) ≤ d n) ∧
      ∀ γ a : ℝ, 0 < γ → 0 ≤ a → a < 1/11 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∀ (z : Cube (n*L)) (s : ℝ), γ*((n*L:ℕ):ℝ)^(-a) ≤ s/(n*L:ℕ) →
        (∀ y, s ≤ wt (rhs (A n) z y)) →
        RankLB (raw (A n) z s) (exp (c*((n*L:ℕ):ℝ)^((1-11*a)/7))) := by
  obtain ⟨L,α,hL,hα,hh⟩ := hosts hδ hδ'
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  choose! A t b d h using hN
  refine ⟨L,A,b,d,hL,?_,?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact ⟨(h n hn).1,(h n hn).2.2.2⟩
  · intro γ a hγ ha ha'
    obtain ⟨c,hc,hc'⟩ := coset_power hα hγ ha ha'
    have ht : Tendsto (fun n : ℕ => n*L) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hL) tendsto_id
    refine ⟨c,hc,?_⟩
    filter_upwards [eventually_ge_atTop N,ht.eventually hc',ht.eventually (eventually_ge_atTop 1)]
      with n hn hc' hm
    intro z s hs hz
    have hp : 0 < n*L := hm
    apply raw_rank hp
    apply hc' z (h n hn).2.1 (h n hn).2.2.1 hs
    rw [div_le_one (by positivity)]
    exact (hz (zeroWord _)).trans (dist_le _ _)

/-- The unweighted hard starting family. `δ` is the promised violation fraction
of the far coset. In the near coset the exact minimum is `floor(m^(1-a))/m`.
The two shifts are `η` and `ρ * floor(m^(1-a))/m`, respectively. -/
theorem common_lp_family (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1/2)
    (hρ : 0 < ρ) (hr : ρ < 1) (ha : 0 < a) (ha' : a < 1/11) :
    ∃ (L : ℕ) (c c' : ℝ), 1 ≤ L ∧ 0 < c ∧ 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : System (3*n) (n*L)) (b b' : Cube (n*L)) (d : ℝ),
        let m := n*L
        let e := (nearDistance a m:ℝ)
        Regular3Xor A L ∧ Minimum A b d ∧ Minimum A b' e ∧ 1 ≤ e ∧ e < d ∧ δ*m ≤ d ∧
        Requires (slack (rhs A b) (eval A) η) (exp (c*(m:ℝ)^(1/7:ℝ))) ∧
        Requires (slack (rhs A b') (eval A) (ρ*(e/m))) (exp (c'*(m:ℝ)^((1-11*a)/7))) := by
  obtain ⟨L,c,c',hL,hc,hc',hpair⟩ := single_coset hη hηδ hδ hρ hr ha ha'
  refine ⟨L,c/2,c'/2,hL,by positivity,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => n*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hL) tendsto_id
  filter_upwards [hpair, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (near_bounds ha ha' (hη.trans hηδ)),
    ht.eventually (absorb_one hc (by norm_num : (0:ℝ) < 1/7)),
    ht.eventually (absorb_one hc' (by linarith : 0 < (1-11*a)/7))] with n hn hm he h₁ h₂
  obtain ⟨A,b,b',d,hA,hp⟩ := hn
  refine ⟨A,b,b',d,hA,hp.far,hp.near,he.1,hp.different,hp.distant,?_,?_⟩
  · have hs : slack (rhs A b) (eval A) η = cosetSlack A b η := by
      funext x y; rw [slack,dist_coset,cosetSlack]
    rw [hs]; exact hp.normalized.requires h₁
  · have hs := normalized_rank (show 0 < n*L from hm) hp.vanishing
    rw [mul_div_assoc ρ] at hs
    exact hs.requires h₂
end LPPCP
