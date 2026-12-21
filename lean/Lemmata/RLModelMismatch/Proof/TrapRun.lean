module

public import Lemmata.RLModelMismatch.Proof.Instability

@[expose] public section

namespace Lemmata.RLModelMismatch.Trap
open Lemmata.RL ProjectedFlow MeasureTheory Filter
open SignedExample (two)
open scoped Topology ENNReal
noncomputable section

/-- The corrected slow and fast sample directions in that order. Both use the old pair. -/
def directions (tdc : Bool) (θ w : ℝ) (i : Fin 2) : ℝ × ℝ :=
  let d := td θ i
  let m := φ θ i * w
  let B := model.discount * (φ θ 1 + μ θ)
  let h := (d-m) * H i * w
  ((if tdc then d * φ θ i - B*m else (φ θ i - B)*m) - h, (d-m) * φ θ i)

/-- Even the corrected mean identity holds exactly, for both methods. -/
theorem fitted_drift (tdc : Bool) (θ : ℝ) : (
    let w := F (θ-4) / D (θ-4)
    (∑ i, ref.weight i * (directions tdc θ w i).2) = 0 ∧
    (∑ i, ref.weight i * (directions tdc θ w i).1) = -deriv loss θ / 2) := by
  intro w
  rw [(slope θ).deriv]
  have hd : 0 < D (θ-4) := by unfold D; positivity
  cases tdc <;> norm_num [Fin.sum_univ_two,ref,directions,(td_formula θ).1,φ,H,μ,model,two,w] <;>
    constructor <;> field_simp <;> unfold F D <;> try unfold P
  all_goals ring

def slow (n : ℕ) := 1 / (n+1:ℝ) / 4
def fast (r : ℝ) (n : ℕ) := 1 / (n+1:ℝ)^r / 2

theorem steps {r : ℝ} (hr : 1/2 < r) (hr₁ : r < 1) : TwoScales slow (fast r) := by
  have h := power_steps hr hr₁
  refine ⟨h.slow.div (by norm_num : (0:ℝ) < 4),h.fast.div (by norm_num : (0:ℝ) < 2),
    fun _ => by unfold fast; positivity,?_⟩
  have ht := h.ratio.div_const 2
  rw [zero_div] at ht
  exact ht.congr (fun n => by unfold slow fast; ring)

def step (tdc : Bool) (r : ℝ) (n : ℕ) (x : ℝ × ℝ) (i : Fin 2) : ℝ × ℝ :=
  let d := directions tdc x.1 x.2 i
  (clip (-1) 9 (x.1 + slow n * d.1), x.2 + fast r n * d.2)

def run (tdc : Bool) (r : ℝ) (X : ℕ → Fin 2) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 => step tdc r n (run tdc r X n) (X n)

private lemma absorbing (tdc : Bool) (r : ℝ) (n : ℕ) (w : ℝ) (i : Fin 2)
    (hw : tdc = true → w = 8) :
    (step tdc r n (4,w) i).1 = 4 ∧ (tdc = true → (step tdc r n (4,w) i).2 = 8) := by
  cases tdc
  · fin_cases i <;> norm_num [step,directions,(td_formula 4).1,φ,H,μ,model,two,clip]
  · rw [hw rfl]
    fin_cases i <;> norm_num [step,directions,(td_formula 4).1,φ,H,μ,model,two,clip]

/-- Two first-state observations send both methods from zero to the unstable parameter.
After that the slow parameter cannot move, regardless of the observation suffix. -/
theorem trapped (r : ℝ) (X : ℕ → Fin 2) (h0 : X 0 = 0) (h1 : X 1 = 0) (tdc : Bool) :
    ∀ n ≥ 2, (run tdc r X n).1 = 4 ∧ (tdc = true → (run tdc r X n).2 = 8) := by
  have hf : run tdc r X 1 = (if tdc then 4 else 0,8) := by
    cases tdc <;> norm_num [run,step,h0,directions,(td_formula 0).1,φ,H,μ,model,two,clip,slow,fast]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    change (step tdc r 1 (run tdc r X 1) (X 1)).1 = 4 ∧
      (tdc = true → (step tdc r 1 (run tdc r X 1) (X 1)).2 = 8)
    rw [hf,h1]
    cases tdc
    · norm_num [step,directions,(td_formula 0).1,φ,H,μ,model,two,clip,slow]
    · exact absorbing true r 1 8 0 (fun _ => rfl)
  | succ n _ ih =>
    have he : run tdc r X n = (4,(run tdc r X n).2) := Prod.ext ih.1 rfl
    rw [run,he]; exact absorbing _ _ _ _ _ ih.2

abbrev Draws := ℕ × Unit → Fin 2

def prob : Unit → Fin 2 → ℝ := fun _ => ref.weight
lemma row (i : Unit) : IsProbabilityRow (prob i) := ⟨fun j => (ref.pos j).le, ref.total⟩

def law := productLaw prob row

def first (n : ℕ) : Set Draws := {ω | ω (n,()) = 0}

lemma first_prob (n : ℕ) : law (first n) = 1/2 := by
  let P := fun i : ℕ × Unit => (rowPMF (prob i.2) (row i.2)).toMeasure
  have hm := measurableSet_singleton (0 : Fin 2)
  change Measure.infinitePi P ((fun ω : Draws => ω (n,())) ⁻¹' {(0:Fin 2)}) = _
  have hmeas : Measurable (fun ω : Draws => ω (n,())) := measurable_pi_apply _
  rw [← Measure.map_apply hmeas hm,Measure.infinitePi_map_eval]
  unfold P; rw [PMF.toMeasure_apply_singleton _ _ hm]
  norm_num [rowPMF,prob,ref,ENNReal.ofReal_div_of_pos]

def Near (K : ℝ → Prop) (q : ℕ → ℝ × ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∃ z, K z ∧ |z - (q n).1| < ε

/-- A common probability-1/4 event defeats attraction to the stable equilibria and
to the local minima for the *repaired* iterations and projected-residual objective. -/
theorem failure {r : ℝ} (hr : 1/2 < r) (hr₁ : r < 1) :
    TwoScales slow (fast r) ∧ law (first 0 ∩ first 1) = 1/4 ∧
    ∀ ω ∈ first 0 ∩ first 1, ∀ tdc, (∀ n ≥ 2, (run tdc r (fun k => ω (k,())) n).1 = 4) ∧
      ¬ Near (Stable (-1) 9 loss) (run tdc r (fun k => ω (k,()))) ∧
      ¬ Near (fun x => x ∈ Set.Icc (-1) 9 ∧ IsLocalMinOn loss (Set.Icc (-1) 9) x)
        (run tdc r (fun k => ω (k,()))) := by
  refine ⟨steps hr hr₁,?_,fun ω hw tdc => ?_⟩
  · have hi := (product_sampling prob row).1.indepFun
      (show ((0,()) : ℕ × Unit) ≠ (1,()) by decide)
    have hm := measurableSet_singleton (0 : Fin 2)
    have he : law (first 0 ∩ first 1) = law (first 0) * law (first 1) :=
      hi.measure_inter_preimage_eq_mul _ _ hm hm
    rw [he,first_prob,first_prob]
    rw [one_div,one_div,← ENNReal.mul_inv (by left; norm_num) (by left; norm_num)]
    norm_num
  · let X := fun k : ℕ => ω (k,())
    have ht (n) (hn : 2 ≤ n) := (trapped r X hw.1 hw.2 tdc n hn).1
    have he (K : ℝ → Prop) (hk : ∀ x, K x → Stable (-1) 9 loss x ∨
        (IsLocalMinOn loss (Set.Icc (-1) 9) x)) : ¬ Near K (run tdc r X) := by
      intro h
      obtain ⟨n,hn,z,hz,hz'⟩ := ((eventually_ge_atTop 2).and (h (1/2) (by norm_num))).exists
      rw [ht n hn] at hz'
      rcases hk _ hz with hs|hm
      · exact (stable_gap z hs).not_ge hz'.le
      have hb := abs_lt.mp hz'
      have hn := hm.isLocalMin (Icc_mem_nhds (by linarith : -1 < z) (by linarith : z < 9))
      have hd := hn.deriv_eq_zero
      rcases lt_trichotomy z 4 with hl|rfl|hr'
      · exact ((signs hz'.le).1 hl).ne' hd
      · exact nonminimum.2.2 hm
      · exact ((signs hz'.le).2 hr').ne hd
    exact ⟨ht,he _ (fun _ h => .inl h),he _ (fun _ h => .inr h.2)⟩

end
end Lemmata.RLModelMismatch.Trap
