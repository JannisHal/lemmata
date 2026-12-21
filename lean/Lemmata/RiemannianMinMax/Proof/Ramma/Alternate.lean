module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Games

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section Alternation

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

def Game.cap (F : Game T S) := max F.a.G F.b.G

def Game.weight (F : Game T S) := Real.sqrt (F.b.μ / F.a.μ)

theorem Game.pos {U V : Type*} {P : U → Type*} {Q : V → Type*} (F : Game P Q) :
    0 < F.cap := F.a.bound.trans_le (le_max_left ..)

theorem Regular.left (h : Regular A B F) (ha : 0 < F.a.μ) {x p : M} (hx : x ∈ A.X) (hp : p ∈ A.X)
    (v : N) (hv : v ∈ B.X) : F.f x v - F.f p v ≤ F.cap * dist x p :=
  ((h.x v hv).lip ha.le hx hp).trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)

theorem Regular.right (h : Regular A B F) (hb : 0 < F.b.μ) {y q : N} (hy : y ∈ B.X) (hq : q ∈ B.X)
    (u : M) (hu : u ∈ A.X) : F.f u q - F.f u y ≤ F.cap * dist y q := by
  have hh := ((h.y u hu).lip hb.le hy hq).trans
    (mul_le_mul_of_nonneg_right (le_max_right F.a.G F.b.G) dist_nonneg)
  unfold Game.cap
  linarith only [hh]

/-- One round of RABR. The second player sees the new first coordinate. -/
def pairStep [HasExpMap M T] [HasExpMap N S] (A : Domain M D ξ) (B : Domain N D ξ)
    (F : Game T S) (z : M × N) : Paid (M × N) :=
  let x := four A F.a (fun u => F.gx u z.2) z.1
  let y := four B F.b (fun v => F.gy v x.1) z.2
  ((x.1,y.1), x.2+y.2)

theorem pair_spec [HasExpMap M T] [HasExpMap N S] (h : Regular A B F) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    {z : M × N} (hx : z.1 ∈ A.X) (hy : z.2 ∈ B.X) : (
    let r := pairStep A B F z
    IsRABRStep A.X B.X F.f F.a.μ F.b.μ z.1 r.1.1 z.2 r.1.2 ∧
      r.2 = fourCost A F.a + fourCost B F.b) := by
  intro r
  obtain ⟨p,hp,hm⟩ := A.comp.exists_isMinOn ⟨_,hx⟩ (h.x _ hy).cont
  have hmin : IsMinResponse A.X F.f z.2 p := ⟨hp,fun _ hu => hm hu⟩
  obtain ⟨hx',hg,hn⟩ := four_spec (h.x _ hy) ha hx hp hmin.2
  obtain ⟨q,hq⟩ := h.maxResp hx' ⟨_,hy⟩
  obtain ⟨hy',hg',hn'⟩ := four_spec (h.y _ hx') hb hy hq.1 (fun _ hv => neg_le_neg (hq.2 _ hv))
  refine ⟨⟨hx,hy,hx',hy',p,q,hmin,hq,hg,?_⟩,congrArg₂ (· + ·) hn hn'⟩
  rwa [neg_sub_neg] at hg'

def rabr [HasExpMap M T] [HasExpMap N S] (A : Domain M D ξ) (B : Domain N D ξ)
    (F : Game T S) (ε : ℝ) (s : M) (t : N) : Paid (M × N) :=
  repeatCall (pairStep A B F) (s,t) (alternating D F.weight F.cap ε)

def rabrCost (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S) (ε : ℝ) :=
  alternating D F.weight F.cap ε * (fourCost A F.a + fourCost B F.b)

/-- Gap, squared distance and exact call count for the alternating recurrence. No
best-response, proximal accuracy or saddle witnesses are supplied to the algorithm. -/
theorem rabr_spec [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    (hw : 4*F.cross^2 ≤ F.a.μ*F.b.μ) {ε : ℝ} (hε : 0 < ε) {s : M} {t : N}
    (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let r := rabr A B F ε s t
    IsApproxSaddlePointOn A.X B.X F.f ε r.1.1 r.1.2 ∧ r.2 = rabrCost A B F ε ∧
      ∃ p q, IsSaddlePointOn A.X B.X F.f p q ∧
        dist r.1.1 p ^ 2 + dist r.1.2 q ^ 2 ≤ (ε/(2*F.cap))^2) := by
  let n := alternating D F.weight F.cap ε
  let r := repeatCall (pairStep A B F) (s,t)
  have he (k : ℕ) : ((r k).1.1 ∈ A.X ∧ (r k).1.2 ∈ B.X) ∧
      (r k).2 = k * (fourCost A F.a + fourCost B F.b) := by
    apply repeat_spec (P := fun z : M × N => z.1 ∈ A.X ∧ z.2 ∈ B.X) ⟨hs,ht⟩
    intro z hz
    obtain ⟨hstep,hcost⟩ := pair_spec h ha hb hz.1 hz.2
    exact ⟨⟨hstep.2.2.1,hstep.2.2.2.1⟩,hcost⟩
  have hr : IsRABRRun A.X B.X F.f F.a.μ F.b.μ n (fun k => (r k).1.1) (fun k => (r k).1.2) :=
    fun k _ => (pair_spec h ha hb (he k).1.1 (he k).1.2).1
  obtain ⟨p,q,hpq⟩ := h.saddle ha hb hs ht
  have hw' : 0 < F.weight := Real.sqrt_pos.mpr (div_pos hb ha)
  have hh := ramma_innermost_rabr_gap A.cvx B.cvx ha hb hw' F.pos.le
    (fun _ hy => (h.x _ hy).strong.stronglyGeodesicallyConvexOn A.cvx)
    (fun _ hx => (h.y _ hx).strong.stronglyGeodesicallyConvexOn B.cvx) hpq
    (h.weak hpq ha hb hw) hr (he n).1.1 (he n).1.2 (h.left ha (he n).1.1 hpq.1)
    (h.right hb (he n).1.2 hpq.2.1)
  have htol := alternating_spec (w := F.weight) F.pos hε dist_nonneg (A.diam _ hs _ hpq.1)
    dist_nonneg (B.diam _ ht _ hpq.2.1) le_rfl
  refine ⟨⟨hh.1,hh.2.1,fun u hu v hv => (hh.2.2 u hu v hv).trans htol⟩,(he n).2,p,q,hpq,?_⟩
  have hd := rabr_run_rate A.cvx B.cvx ha hb hw'
    (fun _ hy => (h.x _ hy).strong.stronglyGeodesicallyConvexOn A.cvx)
    (fun _ hx => (h.y _ hx).strong.stronglyGeodesicallyConvexOn B.cvx)
    (h.weak hpq ha hb hw) hr n le_rfl
  have hB := F.pos
  rw [mul_comm (2*F.cap),← le_div_iff₀ (by positivity)] at htol
  exact (rabr_unweighted hw' hd).trans (Real.sqrt_le_iff.mp htol).2

end Alternation
end Lemmata.RiemannianMinMax.Ramma
