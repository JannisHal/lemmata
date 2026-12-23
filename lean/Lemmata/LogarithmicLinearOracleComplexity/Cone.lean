module
public import Lemmata.LogarithmicLinearOracleComplexity.Bodies
public import Mathlib.Tactic.Module
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Pointwise
open Set
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X A : Set E} {δ t : ℝ} {x z : E}

/-- Rows of a halfspace description, with possibly negative offsets. -/
def rows (F : ι → E) (h : ι → ℝ) (t : ℝ) (y : E) := ∀ i, ⟪F i,y⟫ ≤ t*h i

theorem rows_scale {F : ι → E} {h : ι → ℝ} (eq : X = {y | rows F h 1 y})
    (hk : IsCompact X) (hne : X.Nonempty) (ht : 0 ≤ t) :
    rows F h t x ↔ ∃ y ∈ X, x = t • y := by
  have mem (a : E) : a ∈ X ↔ ∀ i, ⟪F i,a⟫ ≤ h i := by rw [eq]; simp [rows]
  constructor
  · intro hx
    rcases ht.eq_or_lt with h|h
    · subst t
      obtain ⟨a,ha⟩ := hne
      refine ⟨a,ha,?_⟩
      rw [zero_smul]
      by_contra hn
      obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
        (show Continuous (fun y => y-a) by fun_prop).continuousOn
      let k := (|M|+1)/‖x‖
      have hk' : 0 < k := by unfold k; positivity
      have hm : a+k • x ∈ X := by
        apply (mem _).mpr
        intro i
        rw [inner_add_right,real_inner_smul_right]
        refine (add_le_of_nonpos_right ?_).trans ((mem a).mp ha i)
        exact (mul_nonpos_of_nonneg_of_nonpos hk'.le (by simpa using hx i))
      have hh := hM _ hm
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hk'.le,show k*‖x‖ = |M|+1 from
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)] at hh
      linarith [le_abs_self M]
    · refine ⟨t⁻¹ • x,(mem _).mpr ?_,(smul_inv_smul₀ h.ne' _).symm⟩
      intro i
      rw [real_inner_smul_right,inv_mul_le_iff₀ h]
      exact hx i
  · rintro ⟨y,hy,rfl⟩ i
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left ((mem y).mp hy i) ht

def cone (X : Set E) (δ : ℝ) (x : E) (t : ℝ) :=
  ∃ (a b : ℝ), ∃ y ∈ X, ∃ w ∈ X, ∃ v : E, 0 ≤ a ∧ 0 ≤ b ∧ a+b=t ∧
    ‖v‖ ≤ δ*b ∧ x = a • y - a • w + v

theorem cone_iff (hc : Convex ℝ X) (hne : X.Nonempty) (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    cone X δ x t ↔ ∃ s ∈ body X δ, x = t • s := by
  have zero : (0:E) ∈ body X δ := subset_convexHull ℝ _ (.inr (by simpa using hd : ‖(0:E)‖ ≤ δ))
  constructor
  · rintro ⟨a,b,y,hy,w,hw,v,ha,hb,rfl,hv,rfl⟩
    obtain ⟨u,hu,hu'⟩ : ∃ u : E, ‖u‖ ≤ δ ∧ v = b • u := by
      rcases hb.eq_or_lt with h|h
      · subst b
        rw [mul_zero] at hv
        exact ⟨0,by simpa using hd,by rw [zero_smul]; exact norm_le_zero_iff.mp hv⟩
      · refine ⟨b⁻¹ • v,?_,(smul_inv_smul₀ h.ne' _).symm⟩
        rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ h,mul_comm]
        exact hv
    subst v
    rcases ht.eq_or_lt with h|h
    · have h₁ : a = 0 := by linarith
      have h₂ : b = 0 := by linarith
      exact ⟨_,zero,by simp [h₁,h₂]⟩
    · have hyw : y-w ∈ body X δ := subset_convexHull ℝ _ (.inl ⟨y,hy,w,hw,rfl⟩)
      have hu'' : u ∈ body X δ := subset_convexHull ℝ _ (.inr hu)
      refine ⟨_,(convex_convexHull ℝ _ ) hyw hu'' (div_nonneg ha h.le) (div_nonneg hb h.le)
        (by rw [← add_div,div_self h.ne']),?_⟩
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne',smul_sub]
  · have eq : body X δ = convexJoin ℝ (X-X) {v | ‖v‖ ≤ δ} := by
      have heq : {v | ∃ x ∈ X, ∃ y ∈ X, v = x-y} = X-X := by
        ext; simp only [mem_ofPred,mem_sub,eq_comm]
      rw [body,heq]
      have hball : {v : E | ‖v‖ ≤ δ} = Metric.closedBall 0 δ := by ext; simp [Metric.mem_closedBall]
      rw [hball]
      exact (hc.sub hc).convexHull_union (convex_closedBall _ _) (hne.sub hne)
        ⟨_,Metric.mem_closedBall_self hd⟩
    rw [eq]
    rintro ⟨s,hs,rfl⟩
    obtain ⟨d,hd',v,hv,a,b,ha,hb,_,rfl⟩ := mem_convexJoin.mp hs
    obtain ⟨y,hy,w,hw,rfl⟩ := mem_sub.mp hd'
    refine ⟨t*a,t*b,y,hy,w,hw,(t*b) • v,by positivity,by positivity,by nlinarith,?_,?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm]
      exact mul_le_mul_of_nonneg_right hv (by positivity)
    · module

/-- The sublevel test with both homogenized systems of rows. The
convex-hull membership is the simplex constraint on the columns. -/
theorem socp {F : ι → E} {h : ι → ℝ} (eq : X = {y | rows F h 1 y})
    (hk : IsCompact X) (hc : Convex ℝ X) (hne : X.Nonempty) (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    (∃ (a b : ℝ) (y w v : E), 0 ≤ a ∧ 0 ≤ b ∧ a+b=t ∧ rows F h a y ∧
      rows F h a w ∧ ‖v‖ ≤ δ*b ∧ x = y-w+v) ↔ ∃ s ∈ body X δ, x = t • s := by
  rw [← cone_iff hc hne hd ht]
  constructor
  · rintro ⟨a,b,y,w,v,ha,hb,hs,hy,hw,hv,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (rows_scale eq hk hne ha).mp hy
    obtain ⟨r,hr,rfl⟩ := (rows_scale eq hk hne ha).mp hw
    exact ⟨a,b,u,hu,r,hr,v,ha,hb,hs,hv,rfl⟩
  · rintro ⟨a,b,y,hy,w,hw,v,ha,hb,hs,hv,rfl⟩
    exact ⟨a,b,_,_,v,ha,hb,hs,(rows_scale eq hk hne ha).mpr ⟨y,hy,rfl⟩,
      (rows_scale eq hk hne ha).mpr ⟨w,hw,rfl⟩,hv,rfl⟩

theorem duality [FiniteDimensional ℝ E] (hk : IsCompact X) (hc : Convex ℝ X)
    (hne : X.Nonempty) (hd : 0 < δ) (hf : A.Finite) (ha : A.Nonempty) (z : E) :
    ∃ t, IsLeast {r | ∃ x ∈ convexHull ℝ A, cone X δ (x-z) r} t ∧
      IsGreatest {r | (directions (body X δ) A z r).Nonempty} t := by
  classical
  let S := body X δ
  let K := directions S ∅ z 0
  have ne : hf.toFinset.Nonempty := ⟨_,hf.mem_toFinset.mpr ha.choose_spec⟩
  let L := fun a q => ⟪q,a-z⟫
  let m := fun q => hf.toFinset.inf' ne (fun a => L a q)
  have hm : Continuous m := Continuous.finset_inf'_apply (f := L) ne
    (fun a _ => by unfold L; fun_prop)
  have hz : (0:E) ∈ K := ⟨by intro v _; simp, by simp⟩
  obtain ⟨q,hq,hmax⟩ := (show IsCompact K from dirCompact hd).exists_isMaxOn
    ⟨0,hz⟩ hm.continuousOn
  have hpos : 0 ≤ m q := le_trans (Finset.le_inf' ne (fun a => L a 0) (by simp [L])) (hmax hz)
  have hlow (a) (ha : a ∈ A) : m q ≤ ⟪q,a-z⟫ :=
    Finset.inf'_le (fun a => L a q) (hf.mem_toFinset.mpr ha)
  have hdmax : IsGreatest {r | (directions S A z r).Nonempty} (m q) := by
    refine ⟨⟨q,hq.1,hlow⟩,?_⟩
    rintro r ⟨u,hu,hu'⟩
    exact le_trans (Finset.le_inf' ne (fun a => L a u)
      (fun a h => hu' a (hf.mem_toFinset.mp h))) (hmax (show u ∈ K from ⟨hu,by simp⟩))
  refine ⟨m q,⟨?_,?_⟩,hdmax⟩
  · let T := (Icc (m q) (m q+1) ×ˢ S) ∩ {v : ℝ × E | z + v.1 • v.2 ∈ convexHull ℝ A}
    have hT : IsCompact T := (isCompact_Icc.prod (compactBody hk hc hne hd.le)).inter_right
      ((hf.isClosed_convexHull ℝ).preimage (show Continuous (fun v : ℝ × E => z+v.1 • v.2) by fun_prop))
    have incl : Ioo (m q) (m q+1) ⊆ Prod.fst '' T := by
      intro r hr
      have hr' := hpos.trans_lt hr.1
      rcases witnesses hk hc hne hd.le hf hr' z with ⟨x,hx,v,hv,rfl⟩|h
      · exact ⟨(r,v),⟨⟨⟨hr.1.le,hr.2.le⟩,hv⟩,hx⟩,rfl⟩
      · exact False.elim (hr.1.not_ge (hdmax.2 h))
    have hcl := closure_minimal incl (hT.image continuous_fst).isClosed
    rw [closure_Ioo (by linarith : m q ≠ m q+1)] at hcl
    obtain ⟨⟨r,v⟩,⟨⟨_,hv⟩,hx⟩,he⟩ := hcl (show m q ∈ Icc (m q) (m q+1) from ⟨le_rfl,by linarith⟩)
    change r = m q at he
    subst r
    exact ⟨_,hx,(cone_iff hc hne hd.le hpos).mpr ⟨v,hv,add_sub_cancel_left _ _⟩⟩
  · rintro r ⟨x,hx,h⟩
    have hr : 0 ≤ r := by
      obtain ⟨a,b,_,_,_,_,_,ha,hb,eq,_⟩ := h
      linarith
    have sub : A ⊆ {a | m q + ⟪q,z⟫ ≤ ⟪q,a⟫} := by
      intro a ha
      simpa only [mem_ofPred_eq, inner_sub_right, le_sub_iff_add_le] using hlow a ha
    have hlin : IsLinearMap ℝ (fun a => ⟪q,a⟫) :=
      ⟨by intros; exact inner_add_right _ _ _,by intros; exact real_inner_smul_right _ _ _⟩
    have h₁ : m q + ⟪q,z⟫ ≤ ⟪q,x⟫ := convexHull_min sub (convex_halfSpace_ge hlin _) hx
    obtain ⟨s,hs,eq⟩ := (cone_iff hc hne hd.le hr).mp h
    have h₂ : m q ≤ ⟪q,x-z⟫ := by rw [inner_sub_right]; linarith
    rw [eq,real_inner_smul_right] at h₂
    exact h₂.trans (mul_le_of_le_one_right hr (hq.1 s hs))
end Lemmata.LogarithmicLinearOracleComplexity.PDL
