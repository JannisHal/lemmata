module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Alternate

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section Reconstruction

/-- Use a common target for the envelope and for the final response. -/
def accuracy (a b : Scale) (L ε : ℝ) := target a.μ b.μ (L / b.μ) (2 * max a.G b.G) ε

/-- The gap to request of every regularized saddle call, including at step zero. -/
def request (a b : Scale) (L ξ γ ε : ℝ) := tolerance γ a.μ ξ (accuracy a b L ε)

theorem accuracy_spec {a b : Scale} {L ε : ℝ} (ha : 0 < a.μ) (hb : 0 < b.μ) (hε : 0 < ε) : (
    let t := accuracy a b L ε
    0 < t ∧ 2 * max a.G b.G * Real.sqrt ((2*(L/b.μ)^2+1)*(2*t/a.μ) + 4*t/b.μ) = ε) :=
  target_spec _ ha hb (mul_pos (by norm_num) (a.bound.trans_le (le_max_left ..))) hε

theorem request_pos {a b : Scale} {L ξ γ ε : ℝ} (ha : 0 < a.μ) (hb : 0 < b.μ) (hξ : 1 ≤ ξ)
    (hγ : 0 < γ) (hε : 0 < ε) : 0 < request a b L ξ γ ε :=
  tolerance_pos hγ ha hξ (accuracy_spec (L := L) ha hb hε).1

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

/-- Any full saddle certificate for the regularized game gives an absolute
proximal certificate for the upper envelope, even for an originally weak slice. -/
theorem Regular.certificate (h : Regular A B F) {γ : ℝ} (hγ : 0 < γ)
    (ha : 0 < F.a.μ + γ⁻¹) (hb : 0 < F.b.μ) {c : M} (hc : A.Near c)
    {x : M} {y : N} {τ : ℝ} (hr : IsApproxSaddlePointOn A.X B.X (F.prox A hγ c).f τ x y) :
    ∃ p, IsAbsoluteProx A.X (upperValue B.X F.f) γ τ c p x := by
  have hh := h.prox hγ hc
  obtain ⟨p,q,hpq⟩ := hh.saddle ha hb hr.1 hr.2.1
  have hn := A.comp.bddBelow_image (hh.x y hr.2.1).cont
  exact ⟨p,primal_envelope_prox_certificate hpq h.upper hr.1
    (approximate_saddle_envelope_gaps hpq hr (hh.upper x hr.1) hn).1⟩

/-- Feed the first output of each paid game solve to the acceleration. -/
def first {U V : Type*} (solve : U → Paid (U × V)) (c : U) : Paid U :=
  let r := solve c
  (r.1.1,r.2)

/-- Cost of one level with a uniform charge `C` at every proximal center.
The final maximizing response is performed once, not once per center. -/
def levelCost (B : Domain N D ξ) (a b : Scale) (L γ ε : ℝ) (C : ℕ) :=
  let t := accuracy a b L ε
  (rounds γ a.μ ξ D t + 1)*C + responseCost B b t

/-- Accelerate on the upper envelope, then solve the missing response by
projected descent inside a second acceleration. -/
def level [HasExpMap M T] [HasExpMap N S] (B : Domain N D ξ) (F : Game T S) (γ ε : ℝ) (s : M) (t : N)
    (solve : M → Paid (M × N)) : Paid (M × N) :=
  let α := accuracy F.a F.b F.cross ε
  let x := accelerate D ξ γ F.a.μ α (first solve) s
  let y := response B F.b (fun v => F.gy v x.1) t α
  ((x.1,y.1),x.2+y.2)

/-- Both levels of RAMMA obey the same transfer. The common subproblem gap
is a function of public bounds only, not of any center or exact response. -/
theorem level_spec [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X)
    {solve : M → Paid (M × N)} {C : ℕ}
    (hsolve : ∀ c, A.Near c → IsApproxSaddlePointOn A.X B.X (F.prox A hγ c).f
      (request F.a F.b F.cross ξ γ ε) (solve c).1.1 (solve c).1.2 ∧ (solve c).2 = C) : (
    let r := level B F γ ε s t solve
    IsApproxSaddlePointOn A.X B.X F.f ε r.1.1 r.1.2 ∧ r.2 = levelCost B F.a F.b F.cross γ ε C) := by
  let α := accuracy F.a F.b F.cross ε
  obtain ⟨hα,he⟩ := accuracy_spec (L := F.cross) ha hb hε
  have hsc := Proof.upper_value_strongly_convex A.X B.X F.f F.a.μ ⟨_,ht⟩ h.upper
    (fun _ hv => (h.x _ hv).strong.stronglyGeodesicallyConvexOn A.cvx)
  obtain ⟨hx,hgap,hxCost⟩ := accelerate_spec A hγ ha hα hsc hs (call := first solve) (C := C)
    (fun c hc => ⟨(hsolve c hc).2,h.certificate hγ (add_pos ha (inv_pos.mpr hγ)) hb hc (hsolve c hc).1⟩)
  obtain ⟨hy,hr,hyCost⟩ := response_spec (h.y _ hx) hb ht hα
  refine ⟨?_,congrArg₂ (· + ·) hxCost hyCost⟩
  obtain ⟨p,q,hpq⟩ := h.saddle ha hb hs ht
  obtain ⟨b,hb'⟩ := h.maxResp hx ⟨_,ht⟩
  have h₁ := hgap p hpq.1
  rw [(show IsMaxResponse B.X F.f p q from ⟨hpq.2.1,hpq.2.2.2⟩).upperValue_eq] at h₁
  have h₂ := hr b hb'.1
  rw [neg_sub_neg,← hb'.upperValue_eq] at h₂
  have hd := final_response_distance A.cvx B.cvx ha hb hx hy hpq hb'
    ((h.x q hpq.2.1).strong.stronglyGeodesicallyConvexOn A.cvx)
    ((h.y _ hx).strong.stronglyGeodesicallyConvexOn B.cvx) h₁ h₂ (h.sensitive hpq hb hx hb')
  let r := (level B F γ ε s t solve).1
  let E := (2*(F.cross/F.b.μ)^2+1)*(2*α/F.a.μ) + 4*α/F.b.μ
  have hd' : dist (⟨r.1,r.2⟩ : GProd M N) ⟨p,q⟩ ^ 2 ≤ E := by rw [prod_dist_sq]; exact hd
  have hh := rceg_saddle_last_from_distance F.pos.le hd' hpq ⟨hx,hy⟩ (h.left ha hx hpq.1)
    (h.right hb hy hpq.2.1)
  change 2*F.cap*Real.sqrt E = ε at he
  rwa [he] at hh

end Reconstruction
end Lemmata.RiemannianMinMax.Ramma
