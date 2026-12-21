module

public import Lemmata.RiemannianMinMax.RammaDefs
public import Lemmata.RiemannianMinMax.Proof.AbsoluteRate
public import Lemmata.RiemannianMinMax.Proof.Gaps
public import Lemmata.RiemannianMinMax.Proof.RABR
public import Lemmata.RiemannianMinMax.Proof.RCEG

public section

namespace Lemmata.RiemannianMinMax

open Lemmata.Riemannian Lemmata.RiemannianAcceleration Proof

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {X : Set M} {Y : Set N} {f : M → N → ℝ}

omit [MetricSpace M] [MetricSpace N] in
/-- An approximate saddle supplies both one-sided envelope gaps. Boundedness is needed only
at the candidate because the exact saddle itself supplies the two optimizing responses. -/
theorem approximate_saddle_envelope_gaps {p x : M} {q y : N} {ε : ℝ}
    (hs : IsSaddlePointOn X Y f p q) (h : IsApproxSaddlePointOn X Y f ε x y)
    (hup : BddAbove (f x '' Y)) (hlo : BddBelow ((fun a => f a y) '' X)) :
    upperValue Y f x - f p q ≤ ε ∧ f p q - lowerValue X f y ≤ ε := by
  have hh := (approx_saddle_iff_gap X Y f x y ε h.1 h.2.1 hup hlo).mp h
  have hgap := gap_decomposition X Y f p x q y hs h.1 h.2.1 hup hlo
  exact ⟨hgap.2.2.2.1.trans hh, hgap.2.2.2.2.trans hh⟩

omit [MetricSpace M] [MetricSpace N] in
private theorem max_add_const {g : M → N → ℝ} {a : M} (hY : Y.Nonempty) (h : BddAbove (g a '' Y)) (c : ℝ) :
    upperValue Y (fun u v => g u v + c) a = upperValue Y g a + c := by
  have h' : BddAbove ((fun v => g a v + c) '' Y) := by
    obtain ⟨C, hC⟩ := h
    exact ⟨C + c, fun r ⟨v, hv, hr⟩ => hr ▸ add_le_add_left (hC ⟨v, hv, rfl⟩) c⟩
  apply le_antisymm
  · apply csSup_le (hY.image _)
    rintro _ ⟨v, hv, rfl⟩
    exact add_le_add_left (le_upperValue h hv) c
  · rw [← le_sub_iff_add_le]
    apply csSup_le (hY.image _)
    rintro _ ⟨v, hv, rfl⟩
    have he := le_upperValue (f := fun u v => g u v + c) h' hv
    linarith only [he]

omit [MetricSpace M] [MetricSpace N] in
private theorem min_sub_const {g : M → N → ℝ} {b : N} (hX : X.Nonempty)
    (h : BddBelow ((fun u => g u b) '' X)) (c : ℝ) :
    lowerValue X (fun u v => g u v - c) b = lowerValue X g b - c := by
  have h' : BddBelow ((fun u => g u b - c) '' X) := by
    obtain ⟨C, hC⟩ := h
    exact ⟨C - c, fun r ⟨u, hu, hr⟩ => hr ▸ sub_le_sub_right (hC ⟨u, hu, rfl⟩) c⟩
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    apply le_csInf (hX.image _)
    rintro _ ⟨u, hu, rfl⟩
    have he := lowerValue_le (f := fun u v => g u v - c) h' hu
    linarith only [he]
  · apply le_csInf (hX.image _)
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_sub_right (lowerValue_le h hu) c

omit [MetricSpace N] in
private theorem primal_prox_value_eq {x c : M} {γ : ℝ} (hY : Y.Nonempty) (h : BddAbove (f x '' Y)) :
    upperValue Y (primalProxPayoff f γ c) x = proxValue (upperValue Y f) γ c x := by
  exact max_add_const (g := f) hY h (dist x c ^ 2 / (2 * γ))

private theorem nested_dual_prox_value_eq {c : M} {d y : N} {γ η : ℝ} (hX : X.Nonempty)
    (h : BddBelow ((fun x => primalProxPayoff f γ c x y) '' X)) :
    -lowerValue X (nestedProxPayoff f γ η c d) y =
      proxValue (fun v => -lowerValue X (primalProxPayoff f γ c) v) η d y := by
  have he := min_sub_const (g := primalProxPayoff f γ c) hX h (dist y d ^ 2 / (2 * η))
  change lowerValue X (nestedProxPayoff f γ η c d) y =
    lowerValue X (primalProxPayoff f γ c) y - dist y d ^ 2 / (2 * η) at he
  have ht : proxValue (fun v => -lowerValue X (primalProxPayoff f γ c) v) η d y =
    -lowerValue X (primalProxPayoff f γ c) y + dist y d ^ 2 / (2 * η) := rfl
  rw [he, ht]
  ring

omit [MetricSpace N] in
/-- An exact saddle of the inner game identifies the minimizing response for the
outer proximal objective. A sufficiently small upper gap is its absolute accuracy test. -/
theorem primal_envelope_prox_certificate {c p x : M} {q : N} {γ ε : ℝ}
    (hs : IsSaddlePointOn X Y (primalProxPayoff f γ c) p q)
    (hb : ∀ u ∈ X, BddAbove (f u '' Y)) (hx : x ∈ X)
    (hgap : upperValue Y (primalProxPayoff f γ c) x - primalProxPayoff f γ c p q ≤ ε) :
    IsAbsoluteProx X (upperValue Y f) γ ε c p x := by
  have hne : Y.Nonempty := ⟨q, hs.2.1⟩
  have he := (show IsMaxResponse Y (primalProxPayoff f γ c) p q from ⟨hs.2.1, hs.2.2.2⟩).upperValue_eq
  have hval (a : M) (ha : a ∈ X) := primal_prox_value_eq (c := c) (γ := γ) hne (hb a ha)
  rw [← he, hval _ hx, hval _ hs.1] at hgap
  refine ⟨⟨hs.1, fun a ha => ?_⟩, hx, (sub_le_iff_le_add.mp hgap).trans_eq (add_comm _ _)⟩
  change proxValue (upperValue Y f) γ c p ≤ proxValue (upperValue Y f) γ c a
  rw [← hval _ hs.1, he, ← hval _ ha]
  have hbd : BddAbove (primalProxPayoff f γ c a '' Y) := by
    obtain ⟨C, hC⟩ := hb a ha
    exact ⟨C + dist a c ^ 2 / (2 * γ), fun r ⟨v, hv, hr⟩ => hr ▸
      add_le_add_left (hC ⟨v, hv, rfl⟩) _⟩
  exact (hs.2.2.1 a ha).trans (le_upperValue hbd hs.2.1)

/-- An approximate saddle of the twice-regularized game certifies the inner
absolute proximal test for the negative lower envelope. -/
theorem nested_dual_prox_certificate {c p x : M} {d q y : N} {γ η ε : ℝ}
    (hs : IsSaddlePointOn X Y (nestedProxPayoff f γ η c d) p q)
    (h : IsApproxSaddlePointOn X Y (nestedProxPayoff f γ η c d) ε x y)
    (hb : ∀ v ∈ Y, BddBelow ((fun u => primalProxPayoff f γ c u v) '' X))
    (hx : BddAbove (nestedProxPayoff f γ η c d x '' Y)) :
    IsAbsoluteProx Y (fun v => -lowerValue X (primalProxPayoff f γ c) v) η ε d q y := by
  have hne : X.Nonempty := ⟨p, hs.1⟩
  have hval (v : N) (hv : v ∈ Y) := nested_dual_prox_value_eq (d := d) (η := η) hne (hb v hv)
  have hbd (v : N) (hv : v ∈ Y) : BddBelow ((fun u => nestedProxPayoff f γ η c d u v) '' X) := by
    obtain ⟨C, hC⟩ := hb v hv
    exact ⟨C - dist v d ^ 2 / (2 * η), fun r ⟨u, hu, hr⟩ => hr ▸ sub_le_sub_right (hC ⟨u, hu, rfl⟩) _⟩
  have he := (show IsMinResponse X (nestedProxPayoff f γ η c d) q p from ⟨hs.1, hs.2.2.1⟩).lowerValue_eq
  have hgap := (approximate_saddle_envelope_gaps hs h hx (hbd y h.2.1)).2
  rw [← he] at hgap
  refine ⟨⟨hs.2.1, fun v hv => ?_⟩, h.2.1, ?_⟩
  · let ψ (v : N) := -lowerValue X (primalProxPayoff f γ c) v
    change proxValue ψ η d q ≤ proxValue ψ η d v
    rw [← hval _ hs.2.1, he, ← hval _ hv, neg_le_neg_iff]
    exact (lowerValue_le (hbd v hv) hs.1).trans (hs.2.2.2 v hv)
  · rw [← hval _ h.2.1, ← hval _ hs.2.1]
    linarith only [hgap]

variable {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- A dual-envelope solve and one approximate minimizing response supply the primal
absolute proximal test under the explicit distance-to-upper-gap bound. This is the
certificate conversion at the end of RAMMA's intermediate loop. -/
theorem middle_prox_certificate (hX : GConvexSet X) (hY : GConvexSet Y)
    {γ μx μy K δx δy G ε : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) (hG : 0 ≤ G)
    {c p x a : M} {q y : N} (hXb : ∀ u ∈ X, BddAbove (f u '' Y)) (hx : x ∈ X) (hy : y ∈ Y)
    (hs : IsSaddlePointOn X Y (primalProxPayoff f γ c) p q)
    (ha : IsMinResponse X (primalProxPayoff f γ c) y a)
    (hc : StronglyGeodesicallyConvexOn X (fun u => primalProxPayoff f γ c u y) μx)
    (hcc : StronglyGeodesicallyConvexOn Y (fun v => -primalProxPayoff f γ c p v) μy)
    (hdual : primalProxPayoff f γ c p q - lowerValue X (primalProxPayoff f γ c) y ≤ δy)
    (hres : primalProxPayoff f γ c x y - lowerValue X (primalProxPayoff f γ c) y ≤ δx)
    (hK : dist a p ≤ K * dist y q)
    (hLip : ∀ v ∈ Y, primalProxPayoff f γ c x v - primalProxPayoff f γ c p v ≤ G * dist x p)
    (hbudget : G * Real.sqrt (4 * δx / μx + (2 * K ^ 2 + 1) * (2 * δy / μy)) ≤ ε) :
    IsAbsoluteProx X (upperValue Y f) γ ε c p x := by
  have hd := approx_min_response_distance X Y (primalProxPayoff f γ c) p x a q y μx μy K δy δx
    hX hY hs hx hy hμx hμy hc hcc ha hdual hres hK
  let E := 4 * δx / μx + (2 * K ^ 2 + 1) * (2 * δy / μy)
  have he : dist x p ^ 2 ≤ E := (le_add_of_nonneg_right (sq_nonneg _)).trans hd
  have hdist : dist x p ≤ Real.sqrt E := (Real.le_sqrt dist_nonneg ((sq_nonneg _).trans he)).mpr he
  apply primal_envelope_prox_certificate hs hXb hx
  rw [sub_le_iff_le_add]
  apply csSup_le (Set.Nonempty.image _ ⟨q, hs.2.1⟩)
  rintro _ ⟨v, hv, rfl⟩
  have hlip := hLip v hv
  have hmax := hs.2.2.2 v hv
  have hB := (mul_le_mul_of_nonneg_left hdist hG).trans hbudget
  linarith only [hlip, hmax, hB]

/-- Final reconstruction from a primal-envelope gap and an approximate maximizing
response. The squared-distance bound is the transposed version of Lemma 11(iii). -/
theorem final_response_distance (hX : GConvexSet X) (hY : GConvexSet Y)
    {μx μy K α β : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {p x : M} {q y b : N} (hx : x ∈ X) (hy : y ∈ Y) (hs : IsSaddlePointOn X Y f p q)
    (hb : IsMaxResponse Y f x b)
    (hcx : StronglyGeodesicallyConvexOn X (fun u => f u q) μx)
    (hcy : StronglyGeodesicallyConvexOn Y (fun v => -f x v) μy)
    (hgap : upperValue Y f x - f p q ≤ α) (hresp : upperValue Y f x - f x y ≤ β)
    (hK : dist b q ≤ K * dist x p) :
    dist x p ^ 2 + dist y q ^ 2 ≤ (2 * K ^ 2 + 1) * (2 * α / μx) + 4 * β / μy := by
  have h1 := hcx.add_le_of_isMinOn hX hs.1 hs.2.2.1 hx
  have h2 := le_upperValue hb.isGreatest.bddAbove hs.2.1
  have hx_sq : dist x p ^ 2 ≤ 2 * α / μx := by
    rw [dist_comm p x] at h1
    rw [le_div_iff₀ hμx]
    linarith only [h1, h2, hgap]
  have h3 := hcy.add_le_of_isMinOn hY hb.1 (fun v hv => neg_le_neg (hb.2 v hv)) hy
  rw [hb.upperValue_eq] at hresp
  have hy_sq : dist y b ^ 2 ≤ 2 * β / μy := by
    rw [dist_comm b y] at h3
    rw [le_div_iff₀ hμy]
    linarith only [h3, hresp]
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle y b q) 2
  have hK_sq := pow_le_pow_left₀ dist_nonneg hK 2
  rw [mul_pow] at hK_sq
  calc
    dist x p ^ 2 + dist y q ^ 2 ≤ (2 * K ^ 2 + 1) * dist x p ^ 2 + 2 * dist y b ^ 2 := by
      nlinarith only [ht, hK_sq, sq_nonneg (dist y b - dist b q)]
    _ ≤ _ := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left hx_sq (by positivity : 0 ≤ 2 * K ^ 2 + 1))
        (mul_le_mul_of_nonneg_left hy_sq (by norm_num : (0 : ℝ) ≤ 2))
      convert hh using 1
      ring

/-- RAMMA's outer certificate: an absolute-accuracy run on the upper envelope followed
by one certified maximizing response produces an approximate saddle point. The center
subroutine certificates can be supplied by the intermediate and inner transfers. -/
theorem ramma_outer_accuracy {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hL : CosineLower M κmax)
    (hH : HessianBound M κmin κmax) (hκ : κmax ≤ 0) {γ μx μy D ξ α β K C : ℝ}
    (hγ : 0 < γ) (hμx : 0 < μx) (hμy : 0 < μy) (hD : 0 ≤ D)
    (hξ : riemaconPenalty κmin D ≤ ξ) (hα : 0 < α) (hC : 0 ≤ C)
    (hX : GConvexSet X) (hY : GConvexSet Y) (hdiam : ∀ a ∈ X, ∀ b ∈ X, dist a b ≤ D)
    (hcx : ∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) μx)
    (hbd : ∀ x ∈ X, BddAbove (f x '' Y))
    {p : M} {q : N} (hs : IsSaddlePointOn X Y f p q) {n : ℕ}
    {c x z : ℕ → M} {w : ∀ k, T (x k)} {y b : N} (hy : y ∈ Y)
    (hb : IsMaxResponse Y f (x n) b)
    (hcy : StronglyGeodesicallyConvexOn Y (fun v => -f (x n) v) μy)
    (hresp : upperValue Y f (x n) - f (x n) y ≤ β) (hK : dist b q ≤ K * dist (x n) p)
    (hxLip : ∀ v ∈ Y, f (x n) v - f p v ≤ C * dist (x n) p)
    (hyLip : ∀ u ∈ X, f u q - f u y ≤ C * dist y q) : (
    let μ := riemaconSCModulus γ ξ μx
    let k := riemaconSCCondition γ μ
    let t := riemaconSCGrowth ξ k
    IsRiemaconSCRun X (upperValue Y f) γ μ D ξ (riemaconSCTolerance k t α) n c z x w →
    Real.logb 2 (2 * dist (c 0) p ^ 2 / (γ * α)) ≤ t * (n : ℝ) →
    IsApproxSaddlePointOn X Y f (2 * C * Real.sqrt ((2 * K ^ 2 + 1) * (2 * α / μx) + 4 * β / μy)) (x n) y) := by
  intro μ k t hrun hbudget
  have hx := hrun.mem le_rfl
  have hsc := upper_value_strongly_convex X Y f μx ⟨q, hs.2.1⟩ hbd hcx
  have hgap := riemaconSC_accuracy_capped_aux hU hL hH hκ hγ hμx hD hξ hα hX hdiam hsc hs.1 hrun hbudget
  rw [(show IsMaxResponse Y f p q from ⟨hs.2.1, hs.2.2.2⟩).upperValue_eq] at hgap
  have hdist := final_response_distance hX hY hμx hμy hx hy hs hb (hcx q hs.2.1) hcy hgap hresp hK
  let s : GProd M N := ⟨p, q⟩
  let u : GProd M N := ⟨x n, y⟩
  have he : dist u s ^ 2 ≤ (2 * K ^ 2 + 1) * (2 * α / μx) + 4 * β / μy := by
    rw [prod_dist_sq]; exact hdist
  exact rceg_saddle_last_from_distance (s := s) (u := u) hC he hs ⟨hx, hy⟩ hxLip hyLip

/-- Compose independently certified absolute proximal solves with the acceleration frame. -/
theorem IsRiemaconSCFrame.toRun {h : M → ℝ} {γ μ D ξ ε : ℝ} {N : ℕ} {x q y : ℕ → M}
    {w : ∀ k, T (y k)} (hf : IsRiemaconSCFrame X γ μ D ξ N x y w)
    (ha : ∀ k ≤ N, IsAbsoluteProx X h γ ε (x k) (q k) (y k)) :
    IsRiemaconSCRun X h γ μ D ξ ε N x q y w :=
  ⟨hf.1, ha 0 (Nat.zero_le _), hf.2.1, fun k hk =>
    ⟨(hf.2.2 k hk).1, ha (k + 1) (Nat.succ_le_of_lt hk), (hf.2.2 k hk).2⟩⟩

/-- Given certified innermost saddle solves, the frame on the negative lower envelope
satisfies the full absolute-accuracy run relation. There is one solve at each center,
including the initial center. -/
theorem ramma_middle_run {γ η μ D ξ ε : ℝ} {c : M} {n : ℕ}
    {p a : ℕ → M} {d q y : ℕ → N} {w : ∀ k, S (y k)}
    (hframe : IsRiemaconSCFrame Y η μ D ξ n d y w)
    (hmin : ∀ v ∈ Y, BddBelow ((fun x => primalProxPayoff f γ c x v) '' X))
    (hinner : ∀ k ≤ n,
      IsSaddlePointOn X Y (nestedProxPayoff f γ η c (d k)) (p k) (q k) ∧
      IsApproxSaddlePointOn X Y (nestedProxPayoff f γ η c (d k)) ε (a k) (y k) ∧
      BddAbove (nestedProxPayoff f γ η c (d k) (a k) '' Y)) :
    IsRiemaconSCRun Y (fun v => -lowerValue X (primalProxPayoff f γ c) v) η μ D ξ ε n d q y w :=
  hframe.toRun fun k hk => nested_dual_prox_certificate (hinner k hk).1 (hinner k hk).2.1 hmin (hinner k hk).2.2

/-- A supplied middle run attains its target at the negative lower envelope. The
positive modulus comes from concavity of the slices of the original payoff. -/
theorem ramma_middle_accuracy {κmin κmax : ℝ} (hU : CosineUpper N κmin) (hL : CosineLower N κmax)
    (hH : HessianBound N κmin κmax) (hκ : κmax ≤ 0) {γ η μy D ξ β : ℝ}
    (hη : 0 < η) (hμy : 0 < μy) (hD : 0 ≤ D) (hξ : riemaconPenalty κmin D ≤ ξ) (hβ : 0 < β)
    (hY : GConvexSet Y) (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ D)
    (hcy : ∀ x ∈ X, StronglyGeodesicallyConvexOn Y (fun y => -f x y) μy)
    {c p : M} {q : N} (hs : IsSaddlePointOn X Y (primalProxPayoff f γ c) p q)
    (hmin : ∀ v ∈ Y, BddBelow ((fun x => primalProxPayoff f γ c x v) '' X))
    {n : ℕ} {d z y : ℕ → N} {w : ∀ k, S (y k)} : (
    let μ := riemaconSCModulus η ξ μy
    let K := riemaconSCCondition η μ
    let t := riemaconSCGrowth ξ K
    IsRiemaconSCRun Y (fun v => -lowerValue X (primalProxPayoff f γ c) v) η μ D ξ
      (riemaconSCTolerance K t β) n d z y w →
    Real.logb 2 (2 * dist (d 0) q ^ 2 / (η * β)) ≤ t * (n : ℝ) →
    primalProxPayoff f γ c p q - lowerValue X (primalProxPayoff f γ c) (y n) ≤ β) := by
  intro μ K t hrun hbudget
  have hy (x : M) (hx : x ∈ X) :
      StronglyGeodesicallyConvexOn Y (fun y => -primalProxPayoff f γ c x y) μy := by
    intro a ha b hb s hs
    have hh := hcy x hx a ha b hb s hs
    dsimp only [primalProxPayoff]
    linarith only [hh]
  have hf := lower_value_strongly_concave X Y (primalProxPayoff f γ c) μy ⟨p, hs.1⟩ hmin hy
  have hh := riemaconSC_accuracy_capped_aux hU hL hH hκ hη hμy hD hξ hβ hY hdiam hf hs.2.1 hrun hbudget
  have he := (show IsMinResponse X (primalProxPayoff f γ c) q p from ⟨hs.1, hs.2.2.1⟩).lowerValue_eq
  change -lowerValue X (primalProxPayoff f γ c) (y n) - (-lowerValue X (primalProxPayoff f γ c) q) ≤ β at hh
  rw [he] at hh
  linarith only [hh]

/-- A complete certified primal call: innermost saddle certificates fill the middle
acceleration frame, and the final slice solve certifies the outer absolute proximal test.
This does not assign a cost to producing the supplied subproblem certificates. -/
theorem ramma_primal_call {κmin κmax : ℝ} (hU : CosineUpper N κmin) (hL : CosineLower N κmax)
    (hH : HessianBound N κmin κmax) (hκ : κmax ≤ 0) {γ η μx μy D ξ δx δy G K ε : ℝ}
    (hη : 0 < η) (hμx : 0 < μx) (hμy : 0 < μy) (hD : 0 ≤ D)
    (hξ : riemaconPenalty κmin D ≤ ξ) (hδy : 0 < δy) (hG : 0 ≤ G)
    (hX : GConvexSet X) (hY : GConvexSet Y) (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, dist a b ≤ D)
    (hcy : ∀ a ∈ X, StronglyGeodesicallyConvexOn Y (fun b => -f a b) μy)
    {c p x a : M} {q : N} (hs : IsSaddlePointOn X Y (primalProxPayoff f γ c) p q)
    (hmin : ∀ v ∈ Y, BddBelow ((fun x => primalProxPayoff f γ c x v) '' X))
    (hmax : ∀ u ∈ X, BddAbove (f u '' Y)) (hx : x ∈ X)
    {n : ℕ} {u p' : ℕ → M} {d q' y : ℕ → N} {w : ∀ k, S (y k)}
    (ha : IsMinResponse X (primalProxPayoff f γ c) (y n) a)
    (hc : StronglyGeodesicallyConvexOn X (fun v => primalProxPayoff f γ c v (y n)) μx)
    (hres : primalProxPayoff f γ c x (y n) - lowerValue X (primalProxPayoff f γ c) (y n) ≤ δx)
    (hK : dist a p ≤ K * dist (y n) q)
    (hLip : ∀ v ∈ Y, primalProxPayoff f γ c x v - primalProxPayoff f γ c p v ≤ G * dist x p)
    (hbudget : G * Real.sqrt (4 * δx / μx + (2 * K ^ 2 + 1) * (2 * δy / μy)) ≤ ε) : (
    let μ := riemaconSCModulus η ξ μy
    let k := riemaconSCCondition η μ
    let t := riemaconSCGrowth ξ k
    IsRiemaconSCFrame Y η μ D ξ n d y w →
    (∀ i ≤ n, IsSaddlePointOn X Y (nestedProxPayoff f γ η c (d i)) (p' i) (q' i) ∧
      IsApproxSaddlePointOn X Y (nestedProxPayoff f γ η c (d i)) (riemaconSCTolerance k t δy) (u i) (y i) ∧
      BddAbove (nestedProxPayoff f γ η c (d i) (u i) '' Y)) →
    Real.logb 2 (2 * dist (d 0) q ^ 2 / (η * δy)) ≤ t * (n : ℝ) →
    IsAbsoluteProx X (upperValue Y f) γ ε c p x) := by
  intro μ k t hframe hinner hn
  have hmid := ramma_middle_run hframe hmin hinner
  have hdual := ramma_middle_accuracy hU hL hH hκ hη hμy hD hξ hδy hY hdiam hcy hs hmin hmid hn
  have hcc : StronglyGeodesicallyConvexOn Y (fun b => -primalProxPayoff f γ c p b) μy := by
    intro a ha b hb s ht
    have hh := hcy p hs.1 a ha b hb s ht
    dsimp only [primalProxPayoff]
    linarith only [hh]
  exact middle_prox_certificate hX hY hμx hμy hG hmax hx (hmid.mem le_rfl) hs ha hc hcc hdual hres hK hLip hbudget

/-- The gap certificate from a weakly coupled solve, as needed by the innermost transfer.
The slice Lipschitz bounds are imposed only for comparing the last output to the saddle. -/
theorem ramma_innermost_rabr_gap (hX : GConvexSet X) (hY : GConvexSet Y)
    {μx μy w C : ℝ} (hμx : 0 < μx) (hμy : 0 < μy) (hw : 0 < w) (hC : 0 ≤ C)
    (hcx : ∀ y ∈ Y, StronglyGeodesicallyConvexOn X (fun x => f x y) μx)
    (hcy : ∀ x ∈ X, StronglyGeodesicallyConvexOn Y (fun y => -f x y) μy)
    {p : M} {q : N} (hs : IsSaddlePointOn X Y f p q) (hresp : RABRSensitivity X Y f w p q)
    {n : ℕ} {x : ℕ → M} {y : ℕ → N} (hrun : IsRABRRun X Y f μx μy n x y)
    (hx : x n ∈ X) (hy : y n ∈ Y)
    (hLipX : ∀ b ∈ Y, f (x n) b - f p b ≤ C * dist (x n) p)
    (hLipY : ∀ a ∈ X, f a q - f a (y n) ≤ C * dist (y n) q) : (
    let E := (1 / 2 : ℝ) ^ n * max (w ^ 2) (w ^ 2)⁻¹ * (dist (x 0) p ^ 2 + dist (y 0) q ^ 2)
    IsApproxSaddlePointOn X Y f (2 * C * Real.sqrt E) (x n) (y n)) := by
  intro E
  have hwgt := rabr_run_rate hX hY hμx hμy hw hcx hcy hresp hrun n le_rfl
  have he := rabr_unweighted hw hwgt
  let s : GProd M N := ⟨p, q⟩
  let u : GProd M N := ⟨x n, y n⟩
  have he' : dist u s ^ 2 ≤ E := by rw [prod_dist_sq]; exact he
  exact rceg_saddle_last_from_distance (s := s) (u := u) hC he' hs ⟨hx, hy⟩ hLipX hLipY

end Lemmata.RiemannianMinMax
