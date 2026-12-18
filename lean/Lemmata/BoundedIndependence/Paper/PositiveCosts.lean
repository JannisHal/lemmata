module

public import Lemmata.BoundedIndependence.Paper.Probabilistic
public import Lemmata.BoundedIndependence.HighRate.Positive
public import Mathlib

/-!
# Theorem D.2 of the main paper, probabilistic part: two positive costs

For the matroids without the efficient-oracle requirement, minimum-cost bases with the two
positive integer costs `1` and `1 + t`, `t = ⌊4(α - 1)⌋ + 1`, need linear and semidefinite
formulations of size `exp(c N)` at every fixed factor `α ≥ 1`. As for the explicit matroids
(`HighRate.Positive`), the normalized cost of a center's complement is the shifted distance
between the row and column strings, and the caps make it nonnegative on the whole region; the
construction is that of `SplitMatroid.joint`, which we repeat to keep its structure.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.Local
open Real (exp)
open scoped Classical

namespace Paper.Positive

section Caps
variable {E P R X Y : Type} [DecidableEq E] [Fintype E] [AddCommGroup P] [Module ℝ P]
  {M : Matroid E} {α β δ u t : ℝ} {m h r d : ℕ} {e : Grid m h ↪ E}
  {φ : X → Cube (Bits m h)} {ψ : Y → Cube (Bits m h)}

lemma pos_column (H : CapsOn M e φ ψ r) (hm : 0 < m) (ht : 0 < t) {ok : P → Prop}
    (F : HighRate.PosModel M ok α t) (x : X) (y : Y) :
    (HighRate.posObjective m t β (F.price (row e (φ x))ᶜ)).atPt (F.point (row e (ψ y))) =
      SplitMatroid.gap β (ψ y) (φ x) := by
  rw [HighRate.posObjective, HighRate.affine_at, F.exact_on _ _ (H.bases y), outside_count,
    row_card, inter_comm, row_inter, SplitMatroid.gap]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  ring

lemma pos_valid (H : CapsOn M e φ ψ r) (hm : 0 < m) (ht : 0 < t) {ok : P → Prop}
    (F : HighRate.PosModel M ok α t) (hα : 0 < α)
    (hc : α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r)) (x : X) (p : P) (hp : ok p) :
    0 ≤ (HighRate.posObjective m t β (F.price (row e (φ x))ᶜ)).atPt p := by
  obtain ⟨B, hB, hv⟩ := F.guarantee (row e (φ x))ᶜ p hp
  rw [outside_count, H.rank B hB] at hv
  have hcap : ((B ∩ row e (φ x)).card : ℝ) ≤ r := by exact_mod_cast H.cap B hB x
  set g := (F.price (row e (φ x))ᶜ).atPt p with hg
  have h1 : (m:ℝ) + t * ((m:ℝ) - r) ≤ α * g := by
    have : t * ((m:ℝ) - r) ≤ t * ((m:ℝ) - (B ∩ row e (φ x)).card) :=
      mul_le_mul_of_nonneg_left (by linarith) ht.le
    linarith
  have h2 : (m:ℝ) + t * (β * m) ≤ g := le_of_mul_le_mul_left (hc.trans h1) hα
  rw [HighRate.posObjective, HighRate.affine_at, sub_nonneg, ← hg]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : (0:ℝ) < (m:ℝ) * t := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  have e1 : (β + 1/t) * ((m:ℝ) * t) = (m:ℝ) + t * (β * m) := by field_simp; ring
  linarith

/-- A formulation of minimum cost with the costs `1`, `1 + t` is an affine formulation of the
shifted distance matrix of the centers and bases. -/
def posLinear (H : CapsOn M e φ ψ r) (hm : 0 < m) (ht : 0 < t) (hα : 0 < α)
    (hc : α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r))
    (F : HighRate.PosLP M P R α t) : AffineLP (minMatrix φ ψ β) P R where
  H := F.H
  point y := F.data.point (row e (ψ y))
  objective x := HighRate.posObjective m t β (F.data.price (row e (φ x))ᶜ)
  feasible _ := F.data.feasible _ (H.bases _)
  exact_on := pos_column H hm ht F.data
  valid := pos_valid H hm ht F.data hα hc

def posPSD (H : CapsOn M e φ ψ r) (hm : 0 < m) (ht : 0 < t) (hα : 0 < α)
    (hc : α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r))
    (F : HighRate.PosSDP M P R α t) : PSD.AffineSDP (minMatrix φ ψ β) P R where
  pencil := F.pencil
  point y := F.data.point (row e (ψ y))
  objective x := HighRate.posObjective m t β (F.data.price (row e (φ x))ᶜ)
  feasible _ := F.data.feasible _ (H.bases _)
  exact_on := pos_column H hm ht F.data
  valid := pos_valid H hm ht F.data hα hc

/-- The finite lower bound for two positive costs on a system of capped centers. -/
theorem pos_finite [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype R]
    (H : CapsOn M e φ ψ r) (hm : 0 < m) (ht : 0 < t) (hα : 0 < α)
    (hc : α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r))
    (hφ : UniformTo φ (2*d)) (hψ : UniformTo ψ (2*d)) (hb : 0 < β)
    (hu : 0 < u) (hd : h ≤ d) (hg : 0 + h*u + δ ≤ β) :
    (HighRate.PosLP M P R α t → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
    (HighRate.PosSDP M P R α t → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
  have hw := gap_witness (φ := φ) (ψ := ψ) hm hb hu hd hg
  constructor
  · intro F
    exact (hw.lp hφ hψ le_rfl hu (posLinear H hm ht hα hc F)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro F
    exact hw.sdp hφ hψ le_rfl hu (posPSD H hm ht hα hc F)

end Caps

section Joint
open Power

/-- `SplitMatroid.joint` with the finite lower bound for two positive costs on the same
matroids: their centers have `m` elements and caps `r` with `4 r ≤ 3 m`, and their row and
column strings are uniform through `2 d` with `d ≥ κ₀ N` and `h₀ ≤ d`. -/
theorem joint_pos {b : ℝ} (hb : b < 2) :
    ∃ (c g : ℝ) (h₀ : ℕ) (κ₀ : ℝ), 0 < c ∧ 0 < g ∧ 0 < κ₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ M : Matroid (Fin N), Tower.Bounds b c M ∧ Tradeoff g N M ∧
        ∃ m r d : ℕ, 0 < m ∧ 4*r ≤ 3*m ∧ κ₀*N ≤ d ∧ h₀ ≤ d ∧
        ∀ (α t β u δ : ℝ) (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R],
          0 < α → 0 < t → 0 < β → 0 < u → 0 + h₀*u + δ ≤ β →
          α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r) →
          (HighRate.PosLP M P R α t → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
          (HighRate.PosSDP M P R α t → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
  obtain ⟨t,ht,ht'⟩ := near_two hb
  have hp : 0 < margin t := by unfold margin; positivity
  obtain ⟨c,u,δ,hc,hu,_,hg,N₀,h₀⟩ := Local.parameters (k := width t) hp (rate_pos ht)
  refine ⟨c,coefficient (width t) (rate t),width t,rate t,hc,coefficient_pos _ (rate_pos ht),
    rate_pos ht,max N₀ (stride t),?_⟩
  intro N hN
  obtain ⟨hN,hS⟩ := max_le_iff.mp hN
  obtain ⟨n,hn,hrate,⟨e⟩⟩ := sizes ht hS
  obtain ⟨hm,hr,ha,hl⟩ := dims ht hn
  obtain ⟨A,G⟩ := generator ht hn
  obtain ⟨hd,hsize⟩ := h₀ N hN n hrate
  have hcaps := G.uniform_caps e hr ha hl
  obtain ⟨hr',⟨F⟩⟩ := upper_two hcaps
  rw [Fintype.card_fin] at hr'
  refine ⟨G.matroid e hr ha,⟨G.all_elements _ _ _,hcaps,hr',⟨F⟩,⟨F.toSDP⟩,?_⟩,
    G.tradeoff e ht hn hrate hd, length t n, limit t n, n, hm, Good.ratio_three ht n, hrate, hd,
    ?_⟩
  · intro P R _ _ _ α hα hα'
    obtain ⟨hL,hD⟩ := G.finite (P := P) (R := R) e hr ha hm (zero_le_one.trans hα)
      (comparison t n (hα'.trans ht')) hp hu hd hg
    exact ⟨fun F => hsize _ (hL F),fun F => hsize _ (hD F)⟩
  · intro α t' β u' δ' P R _ _ _ hα ht'' hβ hu' hg' hcc
    have : Nonempty (Input (length t n)) := ⟨∅⟩
    exact pos_finite (G.cap_bound e hr ha) hm ht'' hα hcc G.uniform_low G.uniform_high hβ hu'
      hd hg'

end Joint

/-- **Theorem D.2, probabilistic part, with two positive costs.** The matroids of
`Paper.probabilistic_cutoff` can be chosen so that, in addition, for every fixed factor `α ≥ 1`
minimum-cost bases with the two positive integer costs `1` and `1 + t`, `t = ⌊4(α - 1)⌋ + 1`,
need linear and semidefinite formulations of size `exp(c_α N)` for all large `N`. -/
theorem probabilistic_positive {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∃ M : (N : ℕ) → Matroid (Fin N),
      (∀ N : ℕ, N₀ ≤ N → Tower.Bounds b c (M N)) ∧
      ∀ α : ℝ, 1 ≤ α → ∃ c' : ℝ, 0 < c' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        HighRate.Family.PosBounds α ((⌊4*(α-1)⌋₊ + 1 : ℕ) : ℝ) c' (M N) := by
  obtain ⟨c, g, h₀, κ₀, hc, hg, hκ₀, N₀, h⟩ := joint_pos hb
  choose A hA using h
  let M : (N : ℕ) → Matroid (Fin N) := fun N =>
    if hn : N₀ ≤ N then A N hn else Matroid.loopyOn Set.univ
  have hm (N : ℕ) (hn : N₀ ≤ N) : Tower.Bounds b c (M N) ∧ Tradeoff g N (M N) ∧
      ∃ m r d : ℕ, 0 < m ∧ 4*r ≤ 3*m ∧ κ₀*N ≤ d ∧ h₀ ≤ d ∧
        ∀ (α t β u δ : ℝ) (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R],
          0 < α → 0 < t → 0 < β → 0 < u → 0 + h₀*u + δ ≤ β →
          α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r) →
          (HighRate.PosLP (M N) P R α t → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
          (HighRate.PosSDP (M N) P R α t →
            δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
    simpa only [M, hn, ↓reduceDIte] using hA N hn
  refine ⟨c, hc, N₀, M, fun N hn => (hm N hn).1, fun α hα => ?_⟩
  -- the integer `t` and a margin `β` with `α (1 + t β) ≤ 1 + t/4`
  set t : ℝ := ((⌊4*(α-1)⌋₊ + 1 : ℕ) : ℝ) with htdef
  have ht4 : 4*(α-1) < t := by
    rw [htdef]; push_cast
    exact Nat.lt_floor_add_one _
  have ht : 0 < t := by rw [htdef]; positivity
  set β := (1 + t/4 - α) / (2*α*t) with hβdef
  have hα0 : 0 < α := by linarith
  have hβ : 0 < β := by rw [hβdef]; apply div_pos <;> nlinarith
  have hcond : α * (1 + t*β) ≤ 1 + t/4 := by
    have : α * (1 + t*β) = (α + 1 + t/4)/2 := by rw [hβdef]; field_simp; ring
    rw [this]; linarith
  obtain ⟨c', u, δ, hc', hu, _, hg', N₂, h₂⟩ :=
    Local.parameters (k := h₀) (γ := 0) (β := β) (κ := κ₀) hβ hκ₀
  refine ⟨c', hc', max N₀ N₂, fun N hN P R _ _ _ => ?_⟩
  obtain ⟨hN₀, hN₂⟩ := max_le_iff.mp hN
  obtain ⟨-, -, m, r, d, hm0, hr, hd, hh, hpos⟩ := hm N hN₀
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hcc : α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r) := by
    have hr' : (r:ℝ) ≤ 3/4 * m := by
      have : ((4*r : ℕ) : ℝ) ≤ ((3*m : ℕ) : ℝ) := by exact_mod_cast hr
      push_cast at this; linarith
    have h1 : α * ((m:ℝ) + t * (β * m)) = α * (1 + t*β) * m := by ring
    have h2 : (1 + t/4) * (m:ℝ) ≤ (m:ℝ) + t * ((m:ℝ) - r) := by nlinarith
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hcond hm'.le).trans h2
  obtain ⟨-, hsz⟩ := h₂ N hN₂ d hd
  obtain ⟨hL, hS⟩ := hpos α t β u δ P R hα0 ht hβ hu (by simpa using hg') hcc
  exact ⟨fun F => hsz _ (hL F), fun F => hsz _ (hS F)⟩

/-- **Theorem D.2 of the main paper, probabilistic part, complete.** For a fixed cutoff
`1 ≤ b < 2` there are matroids `M N` on `N` elements, chosen once, such that for all large `N`:
maximum-weight bases and independent sets need linear and semidefinite formulations of size
`exp(c N)` at every factor up to `b`; every exact extension of the base or independence polytope
needs `exp(c N)`; a linear program with `2N + 1` inequalities works at factor two for all
nonnegative weights; zero-one minimum costs need `exp(c' N^{1 - 3a/2})` at factors up to
`K N^a`; and minimum costs with the two positive integer costs `1` and `1 + ⌊4(α - 1)⌋ + 1`
need `exp(c_α N)` at every fixed factor `α ≥ 1`. -/
theorem probabilistic_all {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∃ M : (N : ℕ) → Matroid (Fin N),
      (∀ N : ℕ, N₀ ≤ N →
        Tower.Bounds b c (M N) ∧
        (∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ), 1 ≤ α → α ≤ b →
          (HighRate.IndepLP (M N) P R α → exp (c * N) ≤ Fintype.card R) ∧
          (HighRate.IndepSDP (M N) P R α → exp (c * N) ≤ Fintype.card R)) ∧
        exactSize (M N) c ∧
        (Fintype.card (HighRate.BoxRows (Fin N)) = 2 * N + 1 ∧ ∃ m : ℕ,
          (∀ I : Finset (Fin N), (M N).Indep ↑I →
            FixedHost.Rank.Feasible (HighRate.boxCard m) (FixedHost.Rank.SplitMatroid.point I)) ∧
          (∀ (w : Fin N → ℝ) (I : Finset (Fin N)),
            ∑ i, w i * FixedHost.Rank.SplitMatroid.point I i = ∑ i ∈ I, w i) ∧
          ∀ (w : Fin N → ℝ), (∀ i, 0 ≤ w i) → ∀ p : Fin N → ℝ,
            FixedHost.Rank.Feasible (HighRate.boxCard m) p →
            ∃ B : Finset (Fin N), (M N).IsBase ↑B ∧ ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i)) ∧
      (∀ K a : ℝ, 0 < K → a < 2/3 →
        ∃ c' : ℝ, 0 < c' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
          ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
            1 ≤ α → α ≤ K*(N:ℝ)^a →
            (MinLP (M N) P R α → exp (c'*(N:ℝ)^FixedHost.Rank.nearDegree a) ≤ Fintype.card R) ∧
            (MinSDP (M N) P R α → exp (c'*(N:ℝ)^FixedHost.Rank.nearDegree a) ≤ Fintype.card R)) ∧
      ∀ α : ℝ, 1 ≤ α → ∃ c' : ℝ, 0 < c' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        HighRate.Family.PosBounds α ((⌊4*(α-1)⌋₊ + 1 : ℕ) : ℝ) c' (M N) := by
  obtain ⟨c, g, h₀, κ₀, hc, hg, hκ₀, N₀, h⟩ := joint_pos hb
  choose A hA using h
  let M : (N : ℕ) → Matroid (Fin N) := fun N =>
    if hn : N₀ ≤ N then A N hn else Matroid.loopyOn Set.univ
  have hm (N : ℕ) (hn : N₀ ≤ N) : Tower.Bounds b c (M N) ∧ Tradeoff g N (M N) ∧
      ∃ m r d : ℕ, 0 < m ∧ 4*r ≤ 3*m ∧ κ₀*N ≤ d ∧ h₀ ≤ d ∧
        ∀ (α t β u δ : ℝ) (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R],
          0 < α → 0 < t → 0 < β → 0 < u → 0 + h₀*u + δ ≤ β →
          α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r) →
          (HighRate.PosLP (M N) P R α t → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
          (HighRate.PosSDP (M N) P R α t →
            δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
    simpa only [M, hn, ↓reduceDIte] using hA N hn
  refine ⟨c, hc, N₀, M, fun N hN => ⟨(hm N hN).1, fun P R _ _ _ α hα hαb =>
    HighRate.bounds_indep (hm N hN).1 P R α hα hαb, (hm N hN).1.exactSize hb1, ?_⟩, ?_, ?_⟩
  · have := HighRate.uniform_factor_two (hm N hN).1.2.1
    simpa [Fintype.card_fin] using this
  · intro K a hK ha
    obtain ⟨c', hc', N₁, h₁⟩ := Tradeoff.lower hg hK ha
    refine ⟨c', hc', max N₀ N₁, fun N hn => ?_⟩
    obtain ⟨h0, h1⟩ := max_le_iff.mp hn
    exact h₁ N h1 _ (hm N h0).2.1
  · intro α hα
    set t : ℝ := ((⌊4*(α-1)⌋₊ + 1 : ℕ) : ℝ) with htdef
    have ht4 : 4*(α-1) < t := by
      rw [htdef]; push_cast
      exact Nat.lt_floor_add_one _
    have ht : 0 < t := by rw [htdef]; positivity
    set β := (1 + t/4 - α) / (2*α*t) with hβdef
    have hα0 : 0 < α := by linarith
    have hβ : 0 < β := by rw [hβdef]; apply div_pos <;> nlinarith
    have hcond : α * (1 + t*β) ≤ 1 + t/4 := by
      have : α * (1 + t*β) = (α + 1 + t/4)/2 := by rw [hβdef]; field_simp; ring
      rw [this]; linarith
    obtain ⟨c', u, δ, hc', hu, _, hg', N₂, h₂⟩ :=
      Local.parameters (k := h₀) (γ := 0) (β := β) (κ := κ₀) hβ hκ₀
    refine ⟨c', hc', max N₀ N₂, fun N hN P R _ _ _ => ?_⟩
    obtain ⟨hN₀, hN₂⟩ := max_le_iff.mp hN
    obtain ⟨-, -, m, r, d, hm0, hr, hd, hh, hpos⟩ := hm N hN₀
    have hm' : (0:ℝ) < m := by exact_mod_cast hm0
    have hcc : α * ((m:ℝ) + t * (β * m)) ≤ (m:ℝ) + t * ((m:ℝ) - r) := by
      have hr' : (r:ℝ) ≤ 3/4 * m := by
        have : ((4*r : ℕ) : ℝ) ≤ ((3*m : ℕ) : ℝ) := by exact_mod_cast hr
        push_cast at this; linarith
      have h1 : α * ((m:ℝ) + t * (β * m)) = α * (1 + t*β) * m := by ring
      have h2 : (1 + t/4) * (m:ℝ) ≤ (m:ℝ) + t * ((m:ℝ) - r) := by nlinarith
      rw [h1]
      exact (mul_le_mul_of_nonneg_right hcond hm'.le).trans h2
    obtain ⟨-, hsz⟩ := h₂ N hN₂ d hd
    obtain ⟨hL, hS⟩ := hpos α t β u δ P R hα0 ht hβ hu (by simpa using hg') hcc
    exact ⟨fun F => hsz _ (hL F), fun F => hsz _ (hS F)⟩

end Paper.Positive

end Lemmata.BoundedIndependence
