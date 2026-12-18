module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Simulation

/-! A genuine route through the gap amplifier to symmetric (1,2)-TSP.
The constants of the expander replacement and the strip simulation are fixed
*before* choosing the smaller source subtraction. This theorem uses the
vanishing-gap family, unlike `LPPCP.TSP.metric_tsp`. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP.Conflict
open TSP
variable {X J V : Type} {B k m n M K d t : ℕ} {u v H r c s η : ℝ}

def factor (B k : ℕ) (v : ℝ) := 1 + v / (4*k*(B+1:ℝ))

lemma margin (hk : 0 < k) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    {N q : ℕ} (hN : N ≤ B*q) :
    factor B k v * (N + (q:ℝ)*(1/(2*k:ℝ)*u)) ≤ N + ((q:ℝ)*v)/k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv' := hu.trans huv
  have hN' : (N:ℝ) ≤ B*(q:ℝ) := by exact_mod_cast hN
  have hp : (0:ℝ) < k := by positivity
  have hsmall : 1/(2*k:ℝ)*u ≤ 1 := by rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  have h1 : (N:ℝ)+q*(1/(2*k:ℝ)*u) ≤ (B+1:ℝ)*q := by
    linarith [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) q)]
  unfold factor; rw [add_mul,one_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ v/(4*k*(B+1:ℝ))))).trans
  rw [show v/(4*k*(B+1:ℝ))*((B+1:ℝ)*q) = v*q/(4*k) by field_simp]
  field_simp; linarith [mul_le_mul_of_nonneg_left huv.le (Nat.cast_nonneg (α := ℝ) q),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hv'.le]

lemma finite_tour [Fintype J] [Nonempty J] [Fintype V] (D : Host X J V)
    (h : Host.LinearSize B k) (hk : 0 < k) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hs : ∀ x y, v ≤ D.bad x y)
    (hr : RankLB (fun x y => D.bad x y - (1/(2*k:ℝ))*u) r) (hH : H+1 ≤ r) :
    ∃ N : ℕ, Fintype.card J ≤ N ∧ N ≤ B * Fintype.card J ∧
      ∀ α : ℝ, 1 ≤ α → α ≤ factor B k v → Needs N α H := by
  classical
  let q := Fintype.card J
  have hq : (0:ℝ) < q := by unfold q; positivity
  obtain ⟨N,hl,hh,sim⟩ := h X J V D (q*v) (fun x y => by
    rw [D.count_bad]; exact mul_le_mul_of_nonneg_left (hs x y) hq.le)
  refine ⟨N,hl,hh,?_⟩
  intro α ha ha' I T E _ _ _ P
  let shift := (q:ℝ)*(1/(2*k:ℝ)*u)
  have he (x : X) (y : V → Bool) : D.bad x y - 1/(2*k:ℝ)*u =
      (q:ℝ)⁻¹ * (((D.errors x y).card:ℝ) - shift) := by
    rw [D.count_bad]; unfold shift q; unfold q at hq; field_simp
  have hg : α*(Fintype.card (Fin N)+shift) ≤ N + ((q:ℝ)*v)/k := by
    rw [Fintype.card_fin]; exact (mul_le_mul_of_nonneg_right ha' (by unfold shift; positivity)).trans
      (margin hk hu huv hv hh)
  have h' : RankLB (fun x y => ((D.errors x y).card:ℝ) - shift) r := by
    intro j hlow; apply hr j; rw [funext fun x => funext (he x)]; exact hlow.scale (by positivity)
  have hi := sim.lower (by linarith : 0 < α) hg h' P
  linarith

lemma amplified_tour {a : X → Cube m} {b : Y → Cube m}
    (Q : Reduction a b η M K d t c s) (hM : 0 < M)
    (h : Host.LinearSize B k) (hk : 0 < k)
    (hc : 0 < mix 1 d*c/(K+1:ℝ)) (hcs : mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ))
    (hs : mix 1 d*s/(K+1:ℝ) < 1)
    (hr : RankLB (slack a b (1/(2*k:ℝ)*η)) r) (hH : H+1 ≤ r - LPPCP.cost Q.B) :
    ∃ N : ℕ, M ≤ N ∧ N ≤ B * ((1+d)*M*(M+1)^t*(K+1)) ∧
      ∀ α : ℝ, 1 ≤ α → α ≤ factor B k (mix 1 d*s/(K+1:ℝ)) → Needs N α H := by
  let D := compiled d Q.C (eval Q.B ∘ a) hM
  have hR := Q.tapes
  have : Nonempty (Checks M K Q.R 1 d) := Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  have hs' (x : X) (y : Quadratic.Var M Q.p K Q.R → Bool) : mix 1 d*s/(K+1:ℝ) ≤ D.bad x y := by
    obtain ⟨w,rfl⟩ := Quadratic.assignment.surjective y
    unfold D; rw [compiled_eq]; exact Q.sound x w
  have hr' : RankLB (fun x y => D.bad x y - 1/(2*k:ℝ)*(mix 1 d*c/(K+1:ℝ))) (r - LPPCP.cost Q.B) := by
    intro i hi
    apply ((Q.retarget (1/(2*k:ℝ))).rank hr) i
    have he : output 1 d Q.C (eval Q.B ∘ a) (1/(2*k:ℝ)*c) =
        fun x w => D.bad x (Quadratic.assignment w) - 1/(2*k:ℝ)*(mix 1 d*c/(K+1:ℝ)) := by
      funext x w; unfold D output; rw [compiled_eq]; ring
    change RankLE (output 1 d Q.C (eval Q.B ∘ a) (1/(2*k:ℝ)*c)) i
    rw [he]; exact hi.restrict id Quadratic.assignment
  obtain ⟨N,hl,hh,hα⟩ := finite_tour D h hk hc hcs hs hs' hr' hH
  rw [checks_card] at hl hh
  have ht := Q.size
  refine ⟨N,le_trans ?_ hl,hh.trans ?_,hα⟩
  · exact (Nat.le_mul_of_pos_left M (by omega : 0 < 1+d)).trans
      ((Nat.le_mul_of_pos_right _ hR).trans (Nat.le_mul_of_pos_right _ (by omega)))
  · gcongr; omega

lemma sample_lower (hm : 0 < m) : m ≤ sampleSize m (1/16) := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h' : (m:ℝ) ≤ 32*m*(1+log m) / (1/16:ℝ)^4 := by
    rw [le_div_iff₀ (by norm_num)]
    norm_num
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (log_nonneg h)]
  exact Nat.cast_le.mp (h'.trans (Nat.le_ceil _))

/-- The city count is between the input check count and a *fixed polynomial*
in it. In particular this gives a fixed-factor stretched-exponential common-LP
lower bound along unbounded city counts, without the direct constant-gap source. -/
theorem pcp_tsp : ∃ (L K d t B : ℕ) (α₀ κ : ℝ), 1 ≤ L ∧ 1 < α₀ ∧ 0 < κ ∧
    ∀ᶠ n : ℕ in atTop,
      let m := n*L
      let M := sampleSize m (1/16)
      ∃ N : ℕ, m ≤ N ∧ N ≤ B*((1+d)*M*(M+1)^t*(K+1)) ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → Needs N α (exp (κ*(m:ℝ)^(1/14:ℝ))) := by
  obtain ⟨B,k,_,hk,h⟩ := Host.linear_size
  obtain ⟨K,d,t,c,s,hc,hcs,hs,reduce⟩ := amplify_linear (ρ := 1/2) (by norm_num) (by norm_num)
  have hv := hc.trans hcs
  let ρ := 1/(2*k:ℝ)*(1/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ < 1 := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold ρ; rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith
  obtain ⟨L,_,κ,hL,_,hκ,pairs⟩ := one_fourteenth (η := 1/8) (δ := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hρ hρ'
  refine ⟨L,K,d,t,B,factor B k (mix 1 d*s/(K+1:ℝ)),κ/2,hL,?_,by positivity,?_⟩
  · unfold factor; exact lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun n : ℕ => n*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hL) tendsto_id
  have habs := exponential_absorbs (by norm_num : (0:ℝ) < 1/14) hκ
    (by positivity : (0:ℝ) < 7+128/(1/16:ℝ)^4)
  norm_num only [show ((1:ℝ)-1/2)/8 = 1/16 by norm_num] at reduce
  filter_upwards [pairs,ht.eventually habs,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num) (by norm_num))]
    with n hn habs hm hnear
  obtain ⟨A,_,b,_,_,hp⟩ := hn
  let m := n*L
  let D := (nearDistance (1/22) m:ℝ)
  let δ := D/m
  have hm' : 0 < m := hm
  have he : δ*m = D := div_mul_cancel₀ _ (by positivity)
  have hδ : δ ≤ 1 := (div_le_one (by positivity)).mpr hp.near.le
  have hsep (x y) : δ ≤ dist (rhs A b x) (eval A y) / m :=
    (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr (he.trans_le ((hp.near.translate x).1 y))
  obtain ⟨Q⟩ := reduce _ A hm' (show 1 ≤ δ*m by rw [he]; exact hnear.1) hδ hsep
  have hrank := normalized_rank hm' hp.vanishing
  rw [mul_div_assoc ρ] at hrank
  unfold ρ at hrank; rw [mul_assoc (1/(2*k:ℝ))] at hrank
  have hM := sampleSize_pos hm' (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨N,hl,hh,hα⟩ := amplified_tour (H := exp (κ/2*(m:ℝ)^(1/14:ℝ))) Q hM h hk hc hcs hs hrank
    (by linarith only [habs,cost_polynomial hm' (by norm_num : (0:ℝ) < 1/16) Q.B])
  exact ⟨N,(sample_lower hm').trans hl,hh,hα⟩
end LPPCP.Conflict
