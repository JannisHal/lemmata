module

public import Lemmata.BoundedIndependence.Paper.Image
public import Lemmata.BoundedIndependence.Paper.BlockSampler
public import Lemmata.BoundedIndependence.LPPCP.Frontier.Equivalence
public import Mathlib

/-!
# Block mixtures (Theorem 8.1 of the companion paper)

Rows mix normalized distances on several blocks of the solution word, clipped at one. In each
block, masks sampled at rate `a/d_j` see at least `a min(ham/d_j, 1) - 2a²` odd parities on every
word and touch each coordinate at density at most `(a + a²)/d_j`. The loss identity then writes
`λ S` as an affine function of the common column parities, positive on the whole verifiable set,
plus a cheap nonnegative defect: an affine feature representation in the sense of the
characterization theorem, hence a scalar reduction to constant-gap unweighted quadratic costs.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.Mixtures
open LPPCP LPPCP.Near

/-! ### The cover of a parity image -/

/-- The six-local presentation of `B(W)` as a cover. -/
def imageCover {M m w G : ℕ} (C : Circuit m w G) (B : System m M) (hm : 0 < m) :
    LPPCP.Frontier.Cover M where
  X := Image.Addr M m w G
  E := Image.Events M m G (G+1+m)
  pin := Sum.inl
  row := Image.row C B hm

lemma imageCover_accepts {M m w G : ℕ} (C : Circuit m w G) (B : System m M) (hM : 0 < M)
    (hm : 0 < m) (v : Cube M) :
    (imageCover C B hm).accepts v ↔ ∃ z u, C.reject z u = false ∧ eval B z = v :=
  (Image.describes C B hM hm v).symm

lemma imageCover_small {M m w G : ℕ} (C : Circuit m w G) (B : System m M) (hM : 0 < M)
    (hm : 0 < m) {b : ℕ} (hb : (M+m+w+G+1)^4 ≤ b) : (imageCover C B hm).Small b := by
  have hs := Image.size C B hM hm
  change 2 * (Fintype.card (Image.Events M m G (G+1+m)) + Fintype.card (Image.Addr M m w G)) ≤ _
    at hs
  refine ⟨?_, ?_, ?_⟩
  · have : M ≤ (M+m+w+G+1)^4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · change Fintype.card (Image.Addr M m w G) ≤ b; omega
  · change Fintype.card (Image.Events M m G (G+1+m)) ≤ b; omega

/-! ### Masks on a block, inside the whole word -/

lemma parity_map {m N : ℕ} (f : Fin m ↪ Fin N) (S : Mask m) (z : Cube N) :
    parity (S.map f) z = parity S (z ∘ f) := by
  apply bit_inj
  rw [bit_parity, bit_parity]
  simp [chi, prod_map]

/-! ### The theorem for one instance -/

section Instance
variable {J : ℕ} (m : Fin J → ℕ)

/-- The blocks of a word. -/
def blk (z : Cube (∑ j, m j)) (j : Fin J) : Cube (m j) := fun i => z (finSigmaFinEquiv ⟨j, i⟩)

/-- The embedding of a block into the whole word. -/
def emb (j : Fin J) : Fin (m j) ↪ Fin (∑ j, m j) :=
  ⟨fun i => finSigmaFinEquiv ⟨j, i⟩, fun i i' h => by
    have := finSigmaFinEquiv.injective h
    simpa using this⟩

lemma blk_emb (z : Cube (∑ j, m j)) (j : Fin J) : z ∘ emb m j = blk m z j := rfl

lemma val_xor_bit (a c : Bool) : val (a ^^ c) = (1 - bit a * bit c) / 2 := by
  cases a <;> cases c <;> norm_num [LPPCP.val, bit]

/-- **Theorem 8.1 of the companion paper, for one instance.** Let the solution words `v y` lie in
the set `W` of words accepted by the circuit `C`, split into `J` blocks of lengths `m j`, and fix
`1 ≤ d j ≤ m j`. Rows choose words `u x` and probabilities `wgt x j`; write
`a_xj(z) = ham(u_xj, z_j)/d_j`. If `Σ_j wgt x j · min(a_xj(z), 1) ≥ β > ρ > 0` for every `z ∈ W`, then
`S x y = Σ_j wgt x j · a_xj(v y) - ρ` has an affine feature representation with a scalar
multiplier (`Features S false true`), with gap `(6 - ρ) a²` for `a = (β - ρ)/8` and size bounded
by `(p + N + w + G + 1)^4 + 2N + 4pN`, where `N = Σ_j m j` and `p = Σ_j ⌈4 (m j + 1)³ / a⁴⌉`. -/
theorem block_mixture (d : Fin J → ℕ) (hd : ∀ j, 1 ≤ d j) (hdm : ∀ j, d j ≤ m j) (hJ : 0 < J)
    {w G : ℕ} (C : Circuit (∑ j, m j) w G) {X Y : Type} (u : X → Cube (∑ j, m j))
    (v : Y → Cube (∑ j, m j)) (hv : ∀ y, ∃ pf, C.reject (v y) pf = false)
    (wgt : X → Fin J → ℝ) (hw : ∀ x j, 0 ≤ wgt x j) (hw1 : ∀ x, ∑ j, wgt x j = 1)
    {β ρ : ℝ} (hρ : 0 < ρ) (hρβ : ρ < β) (hβ1 : β ≤ 1)
    (promise : ∀ x z pf, C.reject z pf = false →
      β ≤ ∑ j, wgt x j * min (dist (blk m (u x) j) (blk m z j) / d j) 1)
    {b : ℕ}
    (hb : (∑ j, ⌈4 * ((m j : ℝ)+1)^3 / ((β - ρ)/8)^4⌉₊ + (∑ j, m j) + w + G + 1)^4 +
      2 * (∑ j, m j) + 4 * (∑ j, ⌈4 * ((m j : ℝ)+1)^3 / ((β - ρ)/8)^4⌉₊) * (∑ j, m j) ≤ b) :
    LPPCP.Frontier.Features
      (fun x y => ∑ j, wgt x j * dist (blk m (u x) j) (blk m (v y) j) / d j - ρ) false true b
      ((6 - ρ) * ((β - ρ)/8)^2) := by
  classical
  set a := (β - ρ)/8 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have ha8 : a ≤ 1/8 := by rw [ha_def]; linarith
  set lam := (1 + a) * a with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam]; nlinarith
  set Mj : Fin J → ℕ := fun j => ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊ with hMj
  have hMpos (j : Fin J) : 0 < Mj j := Nat.ceil_pos.mpr (by positivity)
  -- the samplers of the blocks
  have hsamp : ∀ j, ∃ Bj : System (m j) (Mj j), (∀ i, density Bj i ≤ (a + a^2) / d j) ∧
      ∀ e : Cube (m j), a * min (wt e / d j) 1 - 2 * a^2 ≤ wt (eval Bj e) / Mj j :=
    fun j => BlockSampler.graded_sampler (hd j) (hdm j) ha ha8 (Nat.le_ceil _)
  choose Bj hBd hBs using hsamp
  -- the combined system
  set p := ∑ j, Mj j with hpdef
  have hN : 0 < ∑ j, m j := by
    have h0 := hd ⟨0, hJ⟩
    have h1 := hdm ⟨0, hJ⟩
    exact lt_of_lt_of_le (by omega) (Finset.single_le_sum (f := m) (fun j _ => Nat.zero_le _)
      (mem_univ (⟨0, hJ⟩ : Fin J)))
  have hp : 0 < p := lt_of_lt_of_le (hMpos ⟨0, hJ⟩)
    (Finset.single_le_sum (f := Mj) (fun j _ => Nat.zero_le _) (mem_univ (⟨0, hJ⟩ : Fin J)))
  let eP : (Σ j, Fin (Mj j)) ≃ Fin p := finSigmaFinEquiv
  let fB : (Σ j, Fin (Mj j)) → Mask (∑ j, m j) := fun q => (Bj q.1 q.2).map (emb m q.1)
  let Bf : System (∑ j, m j) p := fun k => fB (eP.symm k)
  have hBf (q : Σ j, Fin (Mj j)) : Bf (eP q) = fB q := by
    simp only [Bf, Equiv.symm_apply_apply]
  have hevalf (z : Cube (∑ j, m j)) (j : Fin J) (t : Fin (Mj j)) :
      eval Bf z (eP ⟨j, t⟩) = eval (Bj j) (blk m z j) t := by
    simp only [eval]; rw [hBf]; simp only [fB]; rw [parity_map]; rfl
  have hsig (f : Fin p → ℝ) : ∑ k, f k = ∑ j, ∑ t : Fin (Mj j), f (eP ⟨j, t⟩) := by
    rw [← Equiv.sum_comp eP f, Fintype.sum_sigma]
  -- the forms
  let c : X → Fin p → Bool := fun x k => eval Bf (u x) k
  have hbit (bb : Bool) : |bit bb| = 1 := by cases bb <;> simp [bit]
  have hAsum (x : X) : ∑ k, wgt x (eP.symm k).1 / (2 * Mj (eP.symm k).1) = 1/2 := by
    rw [hsig]
    simp only [Equiv.symm_apply_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h (j : Fin J) : (Mj j : ℝ) * (wgt x j / (2 * Mj j)) = wgt x j / 2 := by
      have : (Mj j : ℝ) ≠ 0 := by exact_mod_cast (hMpos j).ne'
      field_simp
    simp only [h, ← sum_div, hw1]
  have hlr : 0 ≤ lam * ρ ∧ lam * ρ ≤ 1 := ⟨by positivity, by nlinarith⟩
  let F : X → LPPCP.Frontier.Form p := fun x =>
    { b := 1/2 - lam * ρ
      a := fun k => -(wgt x (eP.symm k).1 / (2 * Mj (eP.symm k).1)) * bit (c x k)
      A := fun k => wgt x (eP.symm k).1 / (2 * Mj (eP.symm k).1)
      dominates := fun k => by
        rw [abs_mul, abs_neg, hbit, mul_one, abs_of_nonneg (div_nonneg (hw _ _) (by positivity))]
      norm := by
        rw [hAsum]
        have : |1/2 - lam * ρ| ≤ 1/2 := abs_le.mpr ⟨by linarith [hlr.2], by linarith [hlr.1]⟩
        linarith }
  -- the value of a form as a mixture of mismatches
  have hvalue (x : X) (v' : Cube p) : (F x).value v' =
      ∑ j, wgt x j / Mj j * ∑ t : Fin (Mj j), val (v' (eP ⟨j, t⟩) ^^ c x (eP ⟨j, t⟩)) -
        lam * ρ := by
    simp only [LPPCP.Frontier.Form.value, LPPCP.Frontier.affine, F]
    rw [hsig]
    simp only [Equiv.symm_apply_apply, val_xor_bit, mul_sum]
    have h (j : Fin J) (t : Fin (Mj j)) : wgt x j / Mj j *
        ((1 - bit (v' (eP ⟨j, t⟩)) * bit (c x (eP ⟨j, t⟩))) / 2) =
        wgt x j / (2 * Mj j) + -(wgt x j / (2 * Mj j)) * bit (c x (eP ⟨j, t⟩)) *
          bit (v' (eP ⟨j, t⟩)) := by
      have : (Mj j : ℝ) ≠ 0 := by exact_mod_cast (hMpos j).ne'
      field_simp; ring
    simp only [h, sum_add_distrib]
    have h2 : ∑ j, ∑ _t : Fin (Mj j), wgt x j / (2 * Mj j) = 1/2 := by
      have := hAsum x; rw [hsig] at this; simpa using this
    rw [h2]; ring
  -- the features of a column and the positivity on the verifiable set
  let s : Y → Cube p := fun y => eval Bf (v y)
  have hmis (z : Cube (∑ j, m j)) (x : X) (j : Fin J) :
      ∑ t : Fin (Mj j), val (eval Bf z (eP ⟨j, t⟩) ^^ c x (eP ⟨j, t⟩)) =
        wt (eval (Bj j) (LPPCP.xor (blk m z j) (blk m (u x) j))) := by
    simp only [c, hevalf, eval_xor, wt, LPPCP.xor]
  have hpos (x : X) (z : Cube (∑ j, m j)) (pf : Cube w) (hz : C.reject z pf = false) :
      (6 - ρ) * a^2 ≤ (F x).value (eval Bf z) := by
    rw [hvalue]
    simp only [hmis]
    have hj (j : Fin J) : wgt x j * (a * min (dist (blk m (u x) j) (blk m z j) / d j) 1 - 2 * a^2) ≤
        wgt x j / Mj j * wt (eval (Bj j) (LPPCP.xor (blk m z j) (blk m (u x) j))) := by
      have h1 := hBs j (LPPCP.xor (blk m z j) (blk m (u x) j))
      have hd' : dist (blk m (u x) j) (blk m z j) = wt (LPPCP.xor (blk m z j) (blk m (u x) j)) := by
        rw [dist_wt]; congr 1; funext i; simp [LPPCP.xor, Bool.xor_comm]
      rw [hd']
      calc wgt x j * (a * min (wt (LPPCP.xor (blk m z j) (blk m (u x) j)) / d j) 1 - 2 * a^2)
          ≤ wgt x j * (wt (eval (Bj j) (LPPCP.xor (blk m z j) (blk m (u x) j))) / Mj j) :=
            mul_le_mul_of_nonneg_left h1 (hw x j)
        _ = _ := by ring
    have hsum := sum_le_sum fun j (_ : j ∈ univ) => hj j
    have hprom := promise x z pf hz
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul] at hsum
    have : a * β ≤ ∑ j, wgt x j * (a * min (dist (blk m (u x) j) (blk m z j) / d j) 1) := by
      have := mul_le_mul_of_nonneg_left hprom ha.le
      rw [mul_sum] at this
      calc a * β ≤ _ := this
        _ = _ := sum_congr rfl fun j _ => by ring
    have hval : (6 - ρ) * a^2 = a * β - 2 * a^2 - lam * ρ := by
      rw [hlam, ha_def]; ring
    rw [hval]
    linarith
  -- the defect
  let α : Fin J → ℝ := fun j => lam * m j / d j
  let R : X → Y → ℝ := fun x y =>
    lam⁻¹ * ∑ j, wgt x j * residual (Bj j) (α j) (LPPCP.xor (blk m (u x) j) (blk m (v y) j))
  have hdens (j : Fin J) (i : Fin (m j)) : density (Bj j) i ≤ α j / m j := by
    have hmj : (0:ℝ) < m j := by
      have := hd j; have := hdm j
      exact_mod_cast (show 0 < m j by omega)
    have : α j / m j = (a + a^2) / d j := by
      simp only [α, hlam]; field_simp
    rw [this]; exact hBd j i
  have hcost : ∑ j, cost (Bj j) ≤ 2 * (∑ j, m j) + 4 * p * (∑ j, m j) := by
    simp only [cost, sum_add_distrib, ← mul_sum, hpdef]
    have h (j : Fin J) : ∑ t, (Bj j t).card ≤ Mj j * m j := by
      calc ∑ t, (Bj j t).card ≤ ∑ _t : Fin (Mj j), m j := sum_le_sum fun t _ => by
            simpa using card_le_univ (Bj j t)
        _ = Mj j * m j := by simp
    have h2 : ∑ j, ∑ t, (Bj j t).card ≤ (∑ j, Mj j) * ∑ j, m j := by
      calc ∑ j, ∑ t, (Bj j t).card ≤ ∑ j, Mj j * m j := sum_le_sum fun j _ => h j
        _ ≤ ∑ j, Mj j * ∑ j, m j := sum_le_sum fun j _ =>
            Nat.mul_le_mul_left _ (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ j))
        _ = (∑ j, Mj j) * ∑ j, m j := by rw [sum_mul]
    nlinarith
  have hRrank : RankLE R b := by
    have h1 := RankLE.sum univ
      (fun j x y => wgt x j * residual (Bj j) (α j) (LPPCP.xor (blk m (u x) j) (blk m (v y) j)))
      (fun j => 1 * cost (Bj j)) (fun j _ =>
        (RankLE.one (fun x => wgt x j) (fun _ : Y => (1:ℝ)) (fun x => hw x j)
          (fun _ => zero_le_one)).mul
          (residual_rank (hdens j) (fun x => blk m (u x) j) (fun y => blk m (v y) j)) |>.mono
          (le_of_eq rfl) |> fun h => by simpa using h)
    have h2 := h1.scale (inv_nonneg.mpr hlam0.le)
    refine h2.mono ?_
    simp only [one_mul]
    calc ∑ j, cost (Bj j) ≤ 2 * (∑ j, m j) + 4 * p * (∑ j, m j) := hcost
      _ ≤ b := le_trans (by omega) hb
  -- the representation
  refine ⟨p, imageCover C Bf hN, F, s, imageCover_small C Bf hp hN ?_, fun h => absurd h (by simp),
    fun y => ?_, fun x v' hv' => ?_, ?_⟩
  · exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hb)
  · obtain ⟨pf, hpf⟩ := hv y
    exact (imageCover_accepts C Bf hp hN _).mpr ⟨v y, pf, hpf, rfl⟩
  · obtain ⟨z, pf, hz, rfl⟩ := (imageCover_accepts C Bf hp hN v').mp hv'
    exact hpos x z pf hz
  · refine ⟨fun _ _ => lam⁻¹, R, ?_, hRrank, fun _ => ⟨lam⁻¹, inv_pos.mpr hlam0, fun _ _ => rfl⟩,
      fun x y => ?_⟩
    · exact (RankLE.const (inv_nonneg.mpr hlam0.le)).mono (le_trans (by omega) hb)
    · -- `λ S = value + Σ_j w_j residual_j`
      have hid (j : Fin J) := parity_identity (Bj j) (α j) 0 (blk m (u x) j) (blk m (v y) j)
      simp only [mul_zero, sub_zero] at hid
      have hval := hvalue x (s y)
      simp only [s, hmis] at hval
      have hdj (j : Fin J) : (d j : ℝ) ≠ 0 := by exact_mod_cast (show 0 < d j from hd j).ne'
      have hmj (j : Fin J) : (m j : ℝ) ≠ 0 := by
        have := hd j; have := hdm j
        exact_mod_cast (show m j ≠ 0 by omega)
      have hM (j : Fin J) : (Mj j : ℝ) ≠ 0 := by exact_mod_cast (hMpos j).ne'
      have hdist (j : Fin J) : wt (eval (Bj j) (LPPCP.xor (blk m (v y) j) (blk m (u x) j))) =
          dist (eval (Bj j) (blk m (u x) j)) (eval (Bj j) (blk m (v y) j)) := by
        rw [dist_wt, ← eval_xor]; congr 2; funext i; simp [LPPCP.xor, Bool.xor_comm]
      simp only [hdist] at hval
      simp only [R]
      rw [hval]
      have hterm (j : Fin J) : wgt x j * dist (blk m (u x) j) (blk m (v y) j) / d j =
          lam⁻¹ * (wgt x j / Mj j * dist (eval (Bj j) (blk m (u x) j)) (eval (Bj j) (blk m (v y) j))) +
          lam⁻¹ * (wgt x j * residual (Bj j) (α j) (LPPCP.xor (blk m (u x) j) (blk m (v y) j))) := by
        have h1 : lam * dist (blk m (u x) j) (blk m (v y) j) / d j =
            dist (eval (Bj j) (blk m (u x) j)) (eval (Bj j) (blk m (v y) j)) / Mj j +
            residual (Bj j) (α j) (LPPCP.xor (blk m (u x) j) (blk m (v y) j)) := by
          rw [← hid j]; simp only [α]; field_simp [hmj j, hdj j]
        have hl : lam ≠ 0 := hlam0.ne'
        calc wgt x j * dist (blk m (u x) j) (blk m (v y) j) / d j
            = lam⁻¹ * (wgt x j * (lam * dist (blk m (u x) j) (blk m (v y) j) / d j)) := by
              field_simp
          _ = _ := by rw [h1]; ring
      simp only [hterm, sum_add_distrib, ← mul_sum]
      field_simp
      ring

end Instance

/-! ### Families -/

/-- One instance of the block-mixture setting. -/
structure Instance (β ρ : ℝ) where
  J : ℕ
  m : Fin J → ℕ
  d : Fin J → ℕ
  hd : ∀ j, 1 ≤ d j
  hdm : ∀ j, d j ≤ m j
  hJ : 0 < J
  w : ℕ
  G : ℕ
  C : Circuit (∑ j, m j) w G
  X : Type
  Y : Type
  [ne : Nonempty Y]
  u : X → Cube (∑ j, m j)
  v : Y → Cube (∑ j, m j)
  hv : ∀ y, ∃ pf, C.reject (v y) pf = false
  wgt : X → Fin J → ℝ
  hw : ∀ x j, 0 ≤ wgt x j
  hw1 : ∀ x, ∑ j, wgt x j = 1
  promise : ∀ x z pf, C.reject z pf = false →
    β ≤ ∑ j, wgt x j * min (dist (blk m (u x) j) (blk m z j) / d j) 1

/-- The matrix of an instance. -/
def Instance.S {β ρ : ℝ} (I : Instance β ρ) (x : I.X) (y : I.Y) : ℝ :=
  ∑ j, I.wgt x j * dist (blk I.m (I.u x) j) (blk I.m (I.v y) j) / I.d j - ρ

lemma size_bound {J : ℕ} (m : Fin J → ℕ) {a : ℝ} (ha : 0 < a) {w G T : ℕ}
    (hT : J + (∑ j, m j) + w + G ≤ T) :
    (∑ j, ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊ + (∑ j, m j) + w + G + 1)^4 +
      2 * (∑ j, m j) + 4 * (∑ j, ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊) * (∑ j, m j) ≤
    ((⌈4 / a^4⌉₊ + 3)^4 + 4 * (⌈4 / a^4⌉₊ + 1) + 2) * (T + 1)^16 := by
  set K := ⌈4 / a^4⌉₊
  have hmT (j : Fin J) : m j ≤ T := by
    have := single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ j); omega
  have hJT : J ≤ T := by omega
  -- the number of masks
  have hp : ∑ j, ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊ ≤ (K + 1) * (T + 1)^4 := by
    have h1 (j : Fin J) : ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊ ≤ (K + 1) * (T + 1)^3 := by
      apply Nat.ceil_le.mpr
      have hK : 4 / a^4 ≤ (K:ℝ) := Nat.le_ceil _
      have hm : ((m j : ℝ)+1)^3 ≤ ((T:ℝ)+1)^3 := by
        have : (m j : ℝ) ≤ T := by exact_mod_cast hmT j
        gcongr
      push_cast
      calc 4 * ((m j : ℝ)+1)^3 / a^4 = (4 / a^4) * ((m j : ℝ)+1)^3 := by ring
        _ ≤ (K:ℝ) * ((T:ℝ)+1)^3 := by gcongr
        _ ≤ ((K:ℝ) + 1) * ((T:ℝ)+1)^3 := by nlinarith [pow_pos (by positivity : (0:ℝ) < (T:ℝ)+1) 3]
    calc ∑ j, ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊ ≤ ∑ _j : Fin J, (K + 1) * (T + 1)^3 :=
          sum_le_sum fun j _ => h1 j
      _ = J * ((K + 1) * (T + 1)^3) := by simp
      _ ≤ (T + 1) * ((K + 1) * (T + 1)^3) := Nat.mul_le_mul_right _ (by omega)
      _ = (K + 1) * (T + 1)^4 := by ring
  set P := ∑ j, ⌈4 * ((m j : ℝ)+1)^3 / a^4⌉₊
  set N := ∑ j, m j
  have hN : N ≤ T := by omega
  have hw' : w + G ≤ T := by omega
  have h1 : 1 ≤ (T + 1)^4 := Nat.one_le_pow _ _ (by omega)
  have hA : P + N + w + G + 1 ≤ (K + 3) * (T + 1)^4 := by
    have h2 : T + 1 ≤ (T + 1)^4 := Nat.le_self_pow (by norm_num) _
    have h3 : N + w + G + 1 ≤ 2 * (T + 1)^4 := by omega
    calc P + N + w + G + 1 = P + (N + w + G + 1) := by ring
      _ ≤ (K + 1) * (T + 1)^4 + 2 * (T + 1)^4 := Nat.add_le_add hp h3
      _ = (K + 3) * (T + 1)^4 := by ring
  have hA4 : (P + N + w + G + 1)^4 ≤ (K + 3)^4 * (T + 1)^16 := by
    calc (P + N + w + G + 1)^4 ≤ ((K + 3) * (T + 1)^4)^4 := Nat.pow_le_pow_left hA 4
      _ = (K + 3)^4 * (T + 1)^16 := by ring
  have hB : 2 * N + 4 * P * N ≤ (4 * (K + 1) + 2) * (T + 1)^16 := by
    have h5 : (T + 1)^5 ≤ (T + 1)^16 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h6 : T + 1 ≤ (T + 1)^16 := Nat.le_self_pow (by norm_num) _
    have h7 : 4 * P * N ≤ 4 * (K + 1) * (T + 1)^16 := by
      calc 4 * P * N ≤ 4 * ((K + 1) * (T + 1)^4) * (T + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) (by omega)
        _ = 4 * (K + 1) * (T + 1)^5 := by ring
        _ ≤ 4 * (K + 1) * (T + 1)^16 := Nat.mul_le_mul_left _ h5
    have h8 : 2 * N ≤ 2 * (T + 1)^16 := by
      have : N ≤ (T + 1)^16 := le_trans (by omega) h6
      omega
    calc 2 * N + 4 * P * N ≤ 2 * (T + 1)^16 + 4 * (K + 1) * (T + 1)^16 := Nat.add_le_add h8 h7
      _ = (4 * (K + 1) + 2) * (T + 1)^16 := by ring
  calc (P + N + w + G + 1)^4 + 2 * N + 4 * P * N
      = (P + N + w + G + 1)^4 + (2 * N + 4 * P * N) := by ring
    _ ≤ (K + 3)^4 * (T + 1)^16 + (4 * (K + 1) + 2) * (T + 1)^16 := Nat.add_le_add hA4 hB
    _ = ((K + 3)^4 + 4 * (K + 1) + 2) * (T + 1)^16 := by ring

/-- Theorem 8.1 under the additional hypothesis `β ≤ 1`. -/
theorem block_mixtures_le {β ρ : ℝ} (hρ : 0 < ρ) (hρβ : ρ < β) (hβ1 : β ≤ 1)
    (F : ℕ → Instance β ρ) (B₀ : Polynomial ℕ)
    (hsize : ∀ n, (F n).J + (∑ j, (F n).m j) + (F n).w + (F n).G ≤ B₀.eval n) :
    LPPCP.Frontier.Compiles (X := fun n => (F n).X) (Y := fun n => (F n).Y)
      (fun n => (F n).S) false true := by
  haveI : ∀ n, Nonempty ((fun n => (F n).Y) n) := fun n => (F n).ne
  apply LPPCP.Frontier.compile
  set a := (β - ρ)/8 with ha_def
  have ha : 0 < a := by rw [ha_def]; linarith
  set K := ⌈4 / a^4⌉₊
  refine ⟨Polynomial.C ((K + 3)^4 + 4 * (K + 1) + 2) * (B₀ + 1)^16, (6 - ρ) * a^2,
    by nlinarith, fun n => ?_⟩
  have hb := size_bound (F n).m ha (hsize n)
  have hev : (Polynomial.C ((K + 3)^4 + 4 * (K + 1) + 2) * (B₀ + 1)^16).eval n =
      ((K + 3)^4 + 4 * (K + 1) + 2) * (B₀.eval n + 1)^16 := by
    simp [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul]
  rw [hev]
  exact block_mixture (F n).m (F n).d (F n).hd (F n).hdm (F n).hJ (F n).C (F n).u (F n).v
    (F n).hv (F n).wgt (F n).hw (F n).hw1 hρ hρβ hβ1 (F n).promise hb

/-- The clipped mixture is at most one. -/
lemma clipped_le_one {β ρ : ℝ} (I : Instance β ρ) (x : I.X) (z : Cube (∑ j, I.m j)) :
    ∑ j, I.wgt x j * min (dist (blk I.m (I.u x) j) (blk I.m z j) / I.d j) 1 ≤ 1 := by
  calc ∑ j, I.wgt x j * min (dist (blk I.m (I.u x) j) (blk I.m z j) / I.d j) 1
      ≤ ∑ j, I.wgt x j := sum_le_sum fun j _ =>
        mul_le_of_le_one_right (I.hw x j) (min_le_right _ _)
    _ = 1 := I.hw1 x

/-- An instance with a weaker promise. -/
def Instance.weaken {β ρ : ℝ} (I : Instance β ρ) {β' ρ' : ℝ}
    (h : ∀ x z pf, I.C.reject z pf = false →
      β' ≤ ∑ j, I.wgt x j * min (dist (blk I.m (I.u x) j) (blk I.m z j) / I.d j) 1) :
    Instance β' ρ' :=
  { I with promise := h }

/-- **Theorem 8.1 of the companion paper.** For a family of block-mixture instances whose number
of blocks, total length and verifier size are polynomially bounded, the matrices
`S x y = Σ_j wgt x j · ham(u_xj, v_j(y))/d_j - ρ` have a scalar reduction to constant-gap
unweighted quadratic costs with polynomial additive overhead (`Compiles S false true`). -/
theorem block_mixtures {β ρ : ℝ} (hρ : 0 < ρ) (hρβ : ρ < β)
    (F : ℕ → Instance β ρ) (B₀ : Polynomial ℕ)
    (hsize : ∀ n, (F n).J + (∑ j, (F n).m j) + (F n).w + (F n).G ≤ B₀.eval n) :
    LPPCP.Frontier.Compiles (X := fun n => (F n).X) (Y := fun n => (F n).Y)
      (fun n => (F n).S) false true := by
  by_cases hρ1 : ρ < 1
  · -- the promise with `min β 1`
    let F' : ℕ → Instance (min β 1) ρ := fun n =>
      (F n).weaken (fun x z pf hz => (min_le_left _ _).trans ((F n).promise x z pf hz))
    exact block_mixtures_le hρ (lt_min hρβ hρ1) (min_le_right _ _) F' B₀ hsize
  · -- no rows at all: the promise exceeds the clipped mixture, which is at most one
    have hX (n : ℕ) : IsEmpty (F n).X := by
      refine ⟨fun x => ?_⟩
      obtain ⟨y⟩ := (F n).ne
      obtain ⟨pf, hpf⟩ := (F n).hv y
      have h1 := (F n).promise x _ pf hpf
      have h2 := clipped_le_one (F n) x ((F n).v y)
      linarith
    let F' : ℕ → Instance 1 (1/2) := fun n =>
      (F n).weaken (fun x _ _ _ => isEmptyElim (α := (F n).X) x)
    have hS : (fun n => (F n).S) = (fun n => (F' n).S) := by
      funext n x
      exact isEmptyElim (α := (F n).X) x
    rw [hS]
    exact block_mixtures_le (by norm_num) (by norm_num) le_rfl F' B₀ hsize

end Paper.Mixtures

end Lemmata.BoundedIndependence
