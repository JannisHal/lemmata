module

public import Lemmata.BoundedIndependence.Paper.TargetsSDP
public import Mathlib

/-!
# Theorem 10.1 of the companion paper at all smaller factors

A formulation that approximates the optimum within a factor `a ≤ α` also certifies the guarantees
used at the factor `α`: for maximization it certifies `a·OPT ≤ α·OPT`, and for minimization
`OPT/a ≥ OPT/α`, since the objectives are nonnegative. So the lower bounds of
`Paper.further_targets_sdp` hold for every factor between one and the one indicated, for
formulations approximating the optimum (`OPT = optMax` or `optMin`) on all instances.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Filter Finset Real Lemmata.ExtendedFormulations
open scoped Classical

namespace Paper

section Opt
variable {Inst Sol : Type} [Finite Sol] [Nonempty Sol]

/-- The optimum of a maximization problem. -/
def optMax (val : Inst → Sol → ℝ) (f : Inst) : ℝ := ⨆ s, val f s

/-- The optimum of a minimization problem. -/
def optMin (val : Inst → Sol → ℝ) (f : Inst) : ℝ := ⨅ s, val f s

variable {val : Inst → Sol → ℝ}

lemma le_optMax (f : Inst) (s : Sol) : val f s ≤ optMax val f :=
  le_ciSup (Set.finite_range _).bddAbove s

lemma optMin_le (f : Inst) (s : Sol) : optMin val f ≤ val f s :=
  ciInf_le (Set.finite_range _).bddBelow s

/-- Lower bounds at the guarantees `(C, C/F)` of a maximization problem with a nonnegative
objective hold for every formulation within a factor `1 ≤ a ≤ F` of the optimum. -/
theorem smaller_max_LP (hnn : ∀ f s, 0 ≤ val f s) {C : Inst → ℝ} {F a : ℝ} (hF : 0 < F)
    (ha : a ≤ F) :
    fcLP 1 val C (fun f => C f / F) ≤ fcLP 1 val (fun f => a * optMax val f) (optMax val) := by
  unfold fcLP
  refine le_iInf₂ fun r ⟨d, L, s, p, w, h⟩ => iInf₂_le r ⟨d, L, s, p, w, h.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 f (fun t => by simpa only [one_mul] using le_optMax f t)
  refine ⟨h1, fun x hx => (h2 x hx).trans ?_⟩
  have hopt : optMax val f ≤ C f / F := ciSup_le fun t => by simpa only [one_mul] using hf t
  have h0 : 0 ≤ optMax val f := (hnn f (Classical.arbitrary _)).trans (le_optMax f _)
  have : F * optMax val f ≤ C f := by rw [le_div_iff₀ hF] at hopt; linarith
  simp only [one_mul]
  nlinarith

theorem smaller_max_SDP (hnn : ∀ f s, 0 ≤ val f s) {C : Inst → ℝ} {F a : ℝ} (hF : 0 < F)
    (ha : a ≤ F) :
    fcSDP 1 val C (fun f => C f / F) ≤ fcSDP 1 val (fun f => a * optMax val f) (optMax val) := by
  unfold fcSDP
  refine le_iInf₂ fun r ⟨d, L, G, p, w, h⟩ => iInf₂_le r ⟨d, L, G, p, w, h.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 f (fun t => by simpa only [one_mul] using le_optMax f t)
  refine ⟨h1, fun x hx => (h2 x hx).trans ?_⟩
  have hopt : optMax val f ≤ C f / F := ciSup_le fun t => by simpa only [one_mul] using hf t
  have h0 : 0 ≤ optMax val f := (hnn f (Classical.arbitrary _)).trans (le_optMax f _)
  have : F * optMax val f ≤ C f := by rw [le_div_iff₀ hF] at hopt; linarith
  simp only [one_mul]
  nlinarith

/-- Lower bounds at the guarantees `(C, F C)` of a minimization problem with a nonnegative
objective hold for every formulation within a factor `1 ≤ a ≤ F` of the optimum. -/
theorem smaller_min_LP (hnn : ∀ f s, 0 ≤ val f s) {C : Inst → ℝ} {F a : ℝ} (ha1 : 0 < a)
    (ha : a ≤ F) :
    fcLP (-1) val C (fun f => F * C f) ≤ fcLP (-1) val (fun f => optMin val f / a) (optMin val) := by
  unfold fcLP
  refine le_iInf₂ fun r ⟨d, L, s, p, w, h⟩ => iInf₂_le r ⟨d, L, s, p, w, h.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 f (fun t => by have := optMin_le (val := val) f t; linarith)
  refine ⟨h1, fun x hx => (h2 x hx).trans ?_⟩
  have hopt : F * C f ≤ optMin val f := le_ciInf fun t => by have := hf t; linarith
  have h0 : 0 ≤ optMin val f := le_ciInf fun t => hnn f t
  have hF : 0 < F := lt_of_lt_of_le ha1 ha
  have : C f ≤ optMin val f / a := by
    rw [le_div_iff₀ ha1]
    have : F * C f * a ≤ optMin val f * a := mul_le_mul_of_nonneg_right hopt ha1.le
    nlinarith
  linarith

theorem smaller_min_SDP (hnn : ∀ f s, 0 ≤ val f s) {C : Inst → ℝ} {F a : ℝ} (ha1 : 0 < a)
    (ha : a ≤ F) :
    fcSDP (-1) val C (fun f => F * C f) ≤
      fcSDP (-1) val (fun f => optMin val f / a) (optMin val) := by
  unfold fcSDP
  refine le_iInf₂ fun r ⟨d, L, G, p, w, h⟩ => iInf₂_le r ⟨d, L, G, p, w, h.1, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 f (fun t => by have := optMin_le (val := val) f t; linarith)
  refine ⟨h1, fun x hx => (h2 x hx).trans ?_⟩
  have hopt : F * C f ≤ optMin val f := le_ciInf fun t => by have := hf t; linarith
  have h0 : 0 ≤ optMin val f := le_ciInf fun t => hnn f t
  have hF : 0 < F := lt_of_lt_of_le ha1 ha
  have : C f ≤ optMin val f / a := by
    rw [le_div_iff₀ ha1]
    have : F * C f * a ≤ optMin val f * a := mul_le_mul_of_nonneg_right hopt ha1.le
    nlinarith
  linarith

/-- The bounds `B` (linear) and `B'` (semidefinite) at every factor `1 ≤ a ≤ F` for maximization. -/
def SmallerMax (B B' : ℕ∞) (val : Inst → Sol → ℝ) (F : ℝ) : Prop :=
  ∀ a : ℝ, 1 ≤ a → a ≤ F →
    B ≤ fcLP 1 val (fun f => a * optMax val f) (optMax val) ∧
    B' ≤ fcSDP 1 val (fun f => a * optMax val f) (optMax val)

/-- The bounds `B` (linear) and `B'` (semidefinite) at every factor `1 ≤ a ≤ F` for
minimization. -/
def SmallerMin (B B' : ℕ∞) (val : Inst → Sol → ℝ) (F : ℝ) : Prop :=
  ∀ a : ℝ, 1 ≤ a → a ≤ F →
    B ≤ fcLP (-1) val (fun f => optMin val f / a) (optMin val) ∧
    B' ≤ fcSDP (-1) val (fun f => optMin val f / a) (optMin val)

lemma SmallerMax.of (hnn : ∀ f s, 0 ≤ val f s) {C : Inst → ℝ} {F : ℝ} (hF : 0 < F)
    {B B' : ℕ∞} (h : B ≤ fcLP 1 val C (fun f => C f / F) ∧ B' ≤ fcSDP 1 val C (fun f => C f / F)) :
    SmallerMax B B' val F := fun _ _ ha =>
  ⟨h.1.trans (smaller_max_LP hnn hF ha), h.2.trans (smaller_max_SDP hnn hF ha)⟩

lemma SmallerMin.of (hnn : ∀ f s, 0 ≤ val f s) {C : Inst → ℝ} {F : ℝ}
    {B B' : ℕ∞} (h : B ≤ fcLP (-1) val C (fun f => F * C f) ∧
      B' ≤ fcSDP (-1) val C (fun f => F * C f)) :
    SmallerMin B B' val F := fun _ ha1 ha =>
  ⟨h.1.trans (smaller_min_LP hnn (by linarith) ha),
    h.2.trans (smaller_min_SDP hnn (by linarith) ha)⟩

end Opt

open LPPCP LPPCP.Conflict LPPCP.Quadratic

/-- The smaller-factor bounds for all families of a conflict host, from the bounds at the
guarantees of `Paper.further_targets_sdp`. -/
theorem smaller_all {X J V : Type} [Fintype J] [Fintype V] (D : Conflict.Host X J V)
    {q u v : ℝ} {B B' : ℕ∞} (hu : u < v) (hv : v < 1)
    (h1 : B ≤ fcLP 1 (fun x (I : D.Stable) => D.profit x I.val) (fun _ => q*(1-u))
        (fun _ => q*(1-u)/(1 + (v-u)/8)) ∧
      B' ≤ fcSDP 1 (fun x (I : D.Stable) => D.profit x I.val) (fun _ => q*(1-u))
        (fun _ => q*(1-u)/(1 + (v-u)/8)))
    (h2 : B ≤ fcLP 1 (fun x (I : D.Clique) => D.profit x I.val) (fun _ => q*(1-u))
        (fun _ => q*(1-u)/(1 + (v-u)/8)) ∧
      B' ≤ fcSDP 1 (fun x (I : D.Clique) => D.profit x I.val) (fun _ => q*(1-u))
        (fun _ => q*(1-u)/(1 + (v-u)/8)))
    (h3 : B ≤ fcLP (-1) (fun x (I : D.Cover) => D.profit x I.val)
        (fun x => (∑ a, D.price x a) - q*(1-u))
        (fun x => (1 + (v-u)/8)*((∑ a, D.price x a) - q*(1-u))) ∧
      B' ≤ fcSDP (-1) (fun x (I : D.Cover) => D.profit x I.val)
        (fun x => (∑ a, D.price x a) - q*(1-u))
        (fun x => (1 + (v-u)/8)*((∑ a, D.price x a) - q*(1-u))))
    (h4 : B ≤ fcLP (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
        (fun x => (∑ a, D.price x a) - q*(1-u))
        (fun x => (1 + (v-u)/8)*((∑ a, D.price x a) - q*(1-u))) ∧
      B' ≤ fcSDP (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
        (fun x => (∑ a, D.price x a) - q*(1-u))
        (fun x => (1 + (v-u)/8)*((∑ a, D.price x a) - q*(1-u))))
    (h5 : B ≤ fcLP (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
        (fun x => (∑ a, D.price x a) - q*(1-u))
        (fun x => (1 + (v-u)/8)*((∑ a, D.price x a) - q*(1-u))) ∧
      B' ≤ fcSDP (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
        (fun x => (∑ a, D.price x a) - q*(1-u))
        (fun x => (1 + (v-u)/8)*((∑ a, D.price x a) - q*(1-u))))
    (h6 : B ≤ fcLP 1 D.sat (fun _ => q*(8-u)) (fun _ => q*(8-u)/((8-u)/(8-v))) ∧
      B' ≤ fcSDP 1 D.sat (fun _ => q*(8-u)) (fun _ => q*(8-u)/((8-u)/(8-v))))
    (h7 : B ≤ fcLP 1 D.weighted (fun x => (∑ a, D.weight x a) - q*u)
        (fun x => ((∑ a, D.weight x a) - q*u)/((8-u)/(8-v))) ∧
      B' ≤ fcSDP 1 D.weighted (fun x => (∑ a, D.weight x a) - q*u)
        (fun x => ((∑ a, D.weight x a) - q*u)/((8-u)/(8-v)))) :
    SmallerMax B B' (fun x (I : D.Stable) => D.profit x I.val) (1 + (v-u)/8) ∧
    SmallerMax B B' (fun x (I : D.Clique) => D.profit x I.val) (1 + (v-u)/8) ∧
    SmallerMin B B' (fun x (I : D.Cover) => D.profit x I.val) (1 + (v-u)/8) ∧
    SmallerMin B B' (fun x (S : Subtype D.Covers) => D.profit x S.val) (1 + (v-u)/8) ∧
    SmallerMin B B' (fun x (S : Subtype D.Hits) => D.profit x S.val) (1 + (v-u)/8) ∧
    SmallerMax B B' D.sat ((8-u)/(8-v)) ∧ SmallerMax B B' D.weighted ((8-u)/(8-v)) := by
  have hα : 0 < 1 + (v-u)/8 := by linarith
  have hα' : 0 < (8-u)/(8-v) := div_pos (by linarith) (by linarith)
  have hprice (x : X) (I : Finset (Vertex J)) : 0 ≤ D.profit x I :=
    sum_nonneg fun a _ => by rcases D.binary x a with h | h <;> rw [h] <;> norm_num
  have : Nonempty D.Stable := ⟨⟨∅, by simp [SimpleGraph.IsIndepSet]⟩⟩
  have : Nonempty D.Clique := ⟨⟨∅, by simp⟩⟩
  have : Nonempty D.Cover := ⟨⟨univ, by intro a b _; simp⟩⟩
  have : Nonempty (Subtype D.Covers) := ⟨⟨univ, (D.covers_iff univ).mpr (by intro a b _; simp)⟩⟩
  have : Nonempty (Subtype D.Hits) :=
    ⟨⟨univ, (D.hits_iff univ).mpr ((D.covers_iff univ).mpr (by intro a b _; simp))⟩⟩
  have hsat (x : X) (w : V → Bool) : 0 ≤ D.sat x w :=
    sum_nonneg fun a _ => by split_ifs <;> norm_num
  have hw (x : X) (w : V → Bool) : 0 ≤ D.weighted x w :=
    sum_nonneg fun a _ => by
      split_ifs
      · exact val_nn _
      · exact le_rfl
  exact ⟨SmallerMax.of (val := fun x (I : D.Stable) => D.profit x I.val)
      (C := fun _ => q*(1-u)) (F := 1 + (v-u)/8) (fun x I => hprice x I.val) hα h1,
    SmallerMax.of (val := fun x (I : D.Clique) => D.profit x I.val)
      (C := fun _ => q*(1-u)) (F := 1 + (v-u)/8) (fun x I => hprice x I.val) hα h2,
    SmallerMin.of (val := fun x (I : D.Cover) => D.profit x I.val)
      (C := fun x => (∑ a, D.price x a) - q*(1-u)) (F := 1 + (v-u)/8)
      (fun x I => hprice x I.val) h3,
    SmallerMin.of (val := fun x (S : Subtype D.Covers) => D.profit x S.val)
      (C := fun x => (∑ a, D.price x a) - q*(1-u)) (F := 1 + (v-u)/8)
      (fun x I => hprice x I.val) h4,
    SmallerMin.of (val := fun x (S : Subtype D.Hits) => D.profit x S.val)
      (C := fun x => (∑ a, D.price x a) - q*(1-u)) (F := 1 + (v-u)/8)
      (fun x I => hprice x I.val) h5,
    SmallerMax.of (val := D.sat) (C := fun _ => q*(8-u)) (F := (8-u)/(8-v)) hsat hα' h6,
    SmallerMax.of (val := D.weighted) (C := fun x => (∑ a, D.weight x a) - q*u)
      (F := (8-u)/(8-v)) hw hα' h7⟩

/-- **Theorem 10.1 of the companion paper, at all smaller factors.** The bounds of
`Paper.further_targets_sdp` at the factors `α` and `α'`, and, for every factor `1 ≤ a` up to
them, the same bounds for formulations within the factor `a` of the optimum. -/
theorem further_targets_all {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c s κ κ' : ℝ), 0 < L ∧ 0 < κ ∧ 0 < κ' ∧
      0 < mix 1 d*c/(K+1:ℝ) ∧ mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ) ∧
      mix 1 d*s/(K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : Amplified (3*n) (L*n) L (sampleSize (L*n) γ) K d t ρ c s
          (exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))))
        (hM : 0 < sampleSize (L*n) γ),
        let D := targetHost A hM
        let u := mix 1 d*c/(K+1:ℝ)
        let v := mix 1 d*s/(K+1:ℝ)
        let α := 1 + (v-u)/8
        let α' := (8-u)/(8-v)
        let q := (Fintype.card (Checks (sampleSize (L*n) γ) K A.Q.R 1 d) : ℝ)
        let B := (⌈exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞)
        let B' := (⌈exp (κ'*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞)
        (-- independent set, clique and vertex cover on the conflict graph `D.graph`
        (B ≤ fcLP 1 (fun x (I : D.Stable) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α) ∧
          B' ≤ fcSDP 1 (fun x (I : D.Stable) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α)) ∧
        (B ≤ fcLP 1 (fun x (I : D.Clique) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α) ∧
          B' ≤ fcSDP 1 (fun x (I : D.Clique) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α)) ∧
        (B ≤ fcLP (-1) (fun x (I : D.Cover) => D.profit x I.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u))) ∧
          B' ≤ fcSDP (-1) (fun x (I : D.Cover) => D.profit x I.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u)))) ∧
        -- frequency-two set cover and pair hitting set
        (B ≤ fcLP (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u))) ∧
          B' ≤ fcSDP (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u)))) ∧
        (B ≤ fcLP (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u))) ∧
          B' ≤ fcSDP (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u)))) ∧
        -- Max-3-SAT, unweighted and with binary weights
        (B ≤ fcLP 1 D.sat (fun _ => q*(8-u)) (fun _ => q*(8-u)/α') ∧
          B' ≤ fcSDP 1 D.sat (fun _ => q*(8-u)) (fun _ => q*(8-u)/α')) ∧
        (B ≤ fcLP 1 D.weighted (fun x => (∑ a, D.weight x a) - q*u)
            (fun x => ((∑ a, D.weight x a) - q*u)/α') ∧
          B' ≤ fcSDP 1 D.weighted (fun x => (∑ a, D.weight x a) - q*u)
            (fun x => ((∑ a, D.weight x a) - q*u)/α'))) ∧
        -- all smaller factors down to one, as approximation factors of the optimum
        SmallerMax B B' (fun x (I : D.Stable) => D.profit x I.val) α ∧
        SmallerMax B B' (fun x (I : D.Clique) => D.profit x I.val) α ∧
        SmallerMin B B' (fun x (I : D.Cover) => D.profit x I.val) α ∧
        SmallerMin B B' (fun x (S : Subtype D.Covers) => D.profit x S.val) α ∧
        SmallerMin B B' (fun x (S : Subtype D.Hits) => D.profit x S.val) α ∧
        SmallerMax B B' D.sat α' ∧ SmallerMax B B' D.weighted α'  := by
  intro γ
  obtain ⟨L, K, d, t, c, s, κ, κ', hL, hκ, hκ', hc, hcs, hs, h⟩ := further_targets_sdp hρ hr
  refine ⟨L, K, d, t, c, s, κ, κ', hL, hκ, hκ', hc, hcs, hs, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨A, hM, hT⟩ := hn
  refine ⟨A, hM, ?_⟩
  intro D u v α α' q B B'
  exact ⟨hT, smaller_all D hcs hs hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2.1 hT.2.2.2.2.2.1
    hT.2.2.2.2.2.2⟩

end Paper

end Lemmata.BoundedIndependence
