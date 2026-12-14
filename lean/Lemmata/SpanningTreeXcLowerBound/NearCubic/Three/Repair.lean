module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Locks

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The number b of fixed coordinates and the maximum number K
of repairs have different roles. A high density allows b much smaller
than K while retaining the original mask tail. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {b : ℕ} {γ ρ : ℝ}

structure Repair (N G : Finset V) (s a d b K : ℕ) (γ ρ : ℝ) : Prop where
  sub : G ⊆ N
  dp : 0 < d
  sp : 0 < s
  fits : d*a+a ≤ s
  space : 4*(s+d*a+a) ≤ 3*G.card
  gp : 0 < γ
  rp : 0 < ρ
  price : b/(d:ℝ) ≤ ρ/16
  short : lockTail b d ≤ γ*ρ/16
  tail : (N.card+1:ℝ)*(1/2)^K ≤ γ*ρ/16

namespace Repair
variable (p : Repair N G s a d b K γ ρ)
include p

omit [DecidableEq V] in
lemma fits_layer : s + d*a + a ≤ G.card := by have := p.space; omega

omit [DecidableEq V] in
lemma tiny (h : γ ≤ density G s B) : lockTail b d ≤ density G s B * ρ/16 :=
  p.short.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h p.rp.le) (by norm_num))

lemma middle_mass [Fintype V] (h : γ ≤ density G s B) :
    γ/2 ≤ density G (s+d*a+a) (middle G a (s+d*a+a) ρ B) := by
  let m := s+d*a+a
  let E := middle G a m ρ B
  have hs : s ≤ m := by unfold m; omega
  have hg : m ≤ G.card := p.fits_layer
  have hρ := p.rp
  have hc : layer G m (fun U => density U s B * riskAt G a B U) ≤ density G s B * ρ/8 := by
    refine (precise_shadow p.dp p.fits le_rfl hg B b).trans ?_
    linarith [p.tiny h,mul_le_mul_of_nonneg_left p.price (density_nn G s B)]
  have he : layer G m (fun U => density U s B*(ρ/4)) ≤
      layer G m (fun U => test (U ∈ E)*(ρ/4) + density U s B*riskAt G a B U) := by
    apply layer_mono
    intro U hu
    by_cases hm : U ∈ E
    · rw [yes hm,one_mul]
      have hle := density_le (hs.trans (mem_powersetCard.mp hu).2.ge) B
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (by positivity) hle)
        (mul_nonneg (density_nn _ _ _) (risk_nn _ _ _ _))
    · rw [no hm,zero_mul,zero_add]
      have hr : ρ/4 ≤ riskAt G a B U :=
        le_of_not_ge (fun hh => hm (mem_filter.mpr ⟨hu,hh⟩))
      exact mul_le_mul_of_nonneg_left hr (density_nn _ _ _)
  rw [layer_post,layer_add,layer_post] at he
  have hb : layer G m (fun U => density U s B) = density G s B :=
    common_mean hs hg _
  rw [hb] at he
  change _ ≤ density G m E * (ρ/4) + _ at he
  apply le_of_mul_le_mul_right _ hρ
  change γ/2 * ρ ≤ density G m E * ρ
  linarith [mul_le_mul_of_nonneg_right h hρ.le]

end Repair

theorem improved [Fintype V] (p : Repair N G s a d b K γ ρ) (h : γ ≤ density G s B) :
    ∃ D : Rule V, RuleFits K B D ∧
      ber N (7/8) (fun R => riskAt G a B (R ∪ D R)) ≤ ρ/2 := by
  let m := s+d*a+a
  let E := middle G a m ρ B
  have hn : 0 < G.card := p.sp.trans_le ((by unfold m; omega : s ≤ m).trans p.fits_layer)
  have hp := p.gp
  have hr := p.rp
  have hg : γ/2 ≤ density G m E := p.middle_mass h
  have he : E.Nonempty := by
    by_contra! hz
    have hh : density G m E = 0 := by simp [density,layer,test,hz]
    linarith
  have hu := distance_tail p.sub p.fits_layer hn p.space he K
  have ha : a ≤ G.card := by have := p.fits_layer; omega
  have hf : ber N (7/8) (fun R => test (absent E K R)) ≤ ρ/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < density G m E by linarith)
    have hsub : (G.card:ℝ) ≤ N.card := by exact_mod_cast card_le_card p.sub
    have hle := mul_le_mul_of_nonneg_right (add_le_add_left hsub 1)
      (by positivity : (0:ℝ) ≤ (1/2)^K)
    refine (hu.trans hle).trans (p.tail.trans ?_)
    linarith [mul_le_mul_of_nonneg_right hg hr.le,mul_pos hp hr]
  refine ⟨attempt K E B,attempt_fits _ _ _,?_⟩
  have hb := ber_mono (G := N) (p := 7/8) (by norm_num) (by norm_num)
    (fun R _ => trial_risk (B := B) (m := m) ha hr.le K R)
  have hlin := ber_lin (G := N) (7/8) 1 1 (fun _ => ρ/4) (fun R => test (absent E K R))
  simp only [one_mul,ber_const] at hlin
  exact hb.trans (hlin.le.trans (by linarith))

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
