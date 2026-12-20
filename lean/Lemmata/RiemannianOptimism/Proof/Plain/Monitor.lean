module

public import Lemmata.RiemannianOptimism.Proof.Plain.Strong

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian Finset

noncomputable section Monitor

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- An absorbing stopping rule. At a successful test, return the secondary
pair `x,y` and charge just the two pilots. Otherwise pass their radius to
`advance`, which already includes both pilots in the price of the round. -/
def Game.monitor [HasExpMap M T] [HasExpMap N S] (G : Game T S) (μ ε : ℝ) (x : M) (y : N) : ℕ → Output M N × Bool
  | 0 => (⟨x,y,x,y,0⟩,false)
  | n+1 =>
    let d := G.monitor μ ε x y n
    if d.2 then d else
      let z := d.1
      let r := G.radius z.x z.y
      if 16*G.L^2/μ*r^2 ≤ ε then ({z with cost := z.cost+2},true) else
        let z' := G.advance (8*G.L/μ) r z.x z.y
        ({z' with cost := z.cost+z'.cost},false)

variable {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R ε : ℝ}

private theorem waiting [HasExpMap M T] [HasExpMap N S] (n : ℕ)
    (hf : ∀ i < n, ε < 16*G.L^2/μ*(G.observed (strong G.L μ) x y i)^2) :
    G.monitor μ ε x y n = (G.run (strong G.L μ) x y n,false) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have he := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    rw [Game.monitor,he]
    have H := not_le.mpr (hf i (Nat.lt_succ_self _))
    unfold Game.observed at H
    simp only [Bool.false_eq_true,↓reduceIte,H]
    rfl

private theorem stopped [HasExpMap M T] [HasExpMap N S] {i : ℕ} (hw : G.monitor μ ε x y i = (G.run (strong G.L μ) x y i,false))
    (hp : 16*G.L^2/μ*(G.observed (strong G.L μ) x y i)^2 ≤ ε) {j : ℕ} (hj : i+1 ≤ j) : (
    let z := G.run (strong G.L μ) x y i
    G.monitor μ ε x y j = ({z with cost := z.cost+2},true)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Game.monitor,hw]
    unfold Game.observed at hp
    simp only [Bool.false_eq_true,↓reduceIte,hp]
  | succ j _ ih => rw [Game.monitor,ih]; rfl

private theorem cost_mono [HasExpMap M T] [HasExpMap N S] (G : Game T S) (c : ℕ → ℝ) (x : M) (y : N) :
    Monotone (fun i => (G.run c x y i).cost) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Game.run]
  exact Nat.le_add_right _ _

/-- Charging every unsuccessful test to the decrease in weighted energy
removes `L/μ` from inside the horizon logarithm. -/
private theorem affordable {L A : ℝ} (hμ : 0 < μ) (hu : μ ≤ L) (hA : 0 ≤ A) (hε : 0 < ε)
    {n : ℕ} (hn : 17*L*Real.log ((32*L*A+ε)/ε) ≤ n*μ) (r : ℕ → ℝ)
    (hr : ∑ i ∈ range (n+1), (ratio L μ)^i * (r i)^2 ≤ 32*A) :
    ∃ k, 16*L^2/μ*(r k)^2 ≤ ε ∧ k ≤ n := by
  have hL := hμ.trans_le hu
  let w := fun i : ℕ => (ratio L μ)^i
  have hw (i : ℕ) : 0 < w i := by unfold w ratio; positivity
  have hd := rate_pow_le_of_log hμ hu (by positivity) hε n hn
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at hd
  have hs : μ*(∑ i ∈ range n, w i) = 16*L*(w n-1) := by
    rw [mul_sum]
    calc
      _ = ∑ i ∈ range n, (16*L*w (i+1)-16*L*w i) := by
        refine sum_congr rfl fun i _ => ?_
        unfold w; rw [pow_succ]; unfold ratio; field_simp; ring
      _ = _ := by rw [sum_range_sub (fun i => 16*L*w i)]; unfold w; rw [pow_zero]; ring
  by_contra! hf
  have hb : (∑ i ∈ range (n+1), w i)*ε ≤ 16*L^2/μ*(32*A) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 16*L^2/μ))
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h =>
      (Nat.lt_succ_iff.mp (mem_range.mp hi)).not_gt (hf i h))) (hw i).le
  rw [sum_range_succ,div_mul_eq_mul_div,le_div_iff₀ hμ] at hb
  change 32*L*A+ε ≤ w n * ε at hd
  linarith only [hb,congrArg (fun z => z*ε) hs,mul_le_mul_of_nonneg_left hd hL.le,
    show 0 < μ*w n*ε from mul_pos (mul_pos hμ (hw n)) hε]

/-- First success, exact price and full-gap guarantee, without a prescribed
horizon. Either bound on the number of completed rounds suffices. -/
theorem monitor_spec [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (hε : 0 < ε) (n : ℕ)
    (hn : 17*G.L*Real.log ((32*G.L*(dist x p^2+dist y q^2)+ε)/ε) ≤ n*μ ∨
      17*G.L*Real.log ((2*G.L^2/μ*(dist x p^2+dist y q^2))/ε) ≤ n*μ) : (
    let c := strong G.L μ
    let z := G.run c x y
    ∃ k ≤ n, (∀ i ≤ k, G.monitor μ ε x y i = (z i,false)) ∧
      (∀ j ≥ k+1, G.monitor μ ε x y j = ({z k with cost := (z k).cost+2},true)) ∧
      ((z k).cost : ℝ)+2 ≤ strongCost G.L μ (zeta G.κ R) n + 2 ∧
      (z k).x ∈ X ∧ (z k).y ∈ Y ∧ ∀ u ∈ X, ∀ v ∈ Y,
        G.f (z k).x v - G.f u (z k).y ≤ ε) := by
  intro c z
  have hL := h.pos
  have success : ∃ j, 16*G.L^2/μ*(G.observed c x y j)^2 ≤ ε ∧ j ≤ n := by
    rcases hn with hn|hn
    · refine affordable hμ h.modulus (by positivity) hε hn _ ?_
      simpa only [pow_zero,mul_one] using (weighted_radii h (strong_spec hμ h.modulus) h₀ (n+1)).1
    · have H := h.strong_energy hμ h₀ n
      have hb : 8*(G.observed c x y n)^2 ≤ ((1+μ/(16*G.L))⁻¹)^n*(dist x p^2+dist y q^2) := H.1.trans H.2
      refine ⟨n,le_trans ?_ (rate_pow_le_of_log hμ h.modulus (by positivity) hε n hn),le_rfl⟩
      convert mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*G.L^2/μ) using 1 <;> ring
  obtain ⟨j,hj,hjn⟩ := success
  have he : ∃ k, 16*G.L^2/μ*(G.observed c x y k)^2 ≤ ε := ⟨j,hj⟩
  let k := Nat.find he
  have hk : k ≤ n := (Nat.find_min' he hj).trans hjn
  have hw (i : ℕ) (hi : i ≤ k) : G.monitor μ ε x y i = (z i,false) :=
    waiting i fun j hj => lt_of_not_ge (Nat.find_min he (hj.trans_le hi))
  obtain ⟨hx,hy,_,_⟩ := current h hμ h₀ k
  have hc : ((z k).cost : ℝ) ≤ (z n).cost := Nat.cast_le.mpr (cost_mono G c x y hk)
  refine ⟨k,hk,hw,fun j hj => stopped (hw k le_rfl) (Nat.find_spec he) hj,
    add_le_add_left (hc.trans (strong_cost h hμ h₀ n)) _,hx,hy,fun u hu v hv => ?_⟩
  exact (pilot_gap h.toRegular hμ hx hy hu hv).trans (Nat.find_spec he)

end Monitor
end Lemmata.RiemannianOptimism.Plain
