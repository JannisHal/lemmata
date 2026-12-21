module

public import Lemmata.RelativeNash.Dimension
public import Lemmata.RelativeNash.Duplicate

@[expose] public section

/-!
Sharp lower bounds at every dimension, for binary matrices with no simultaneous
wins and for strictly positive two-valued games. The binary construction works
with extra additive slack up to (ε+δ)/n when the total satisfies the cutoff. This makes the
strictly positive version a direct consequence with an explicit rational floor.
-/

noncomputable section
namespace Lemmata.RelativeNash
open Real Binary Scaling Duplicate

def Large {n : ℕ} (u : ℝ) (p : Fin n → ℝ) : Prop :=
  log (1+n*u) ≤ 921600 * suppSize p * u

variable {ε δ : ℝ} {n : ℕ}

lemma large_of_count {u : ℝ} (hu : 0 < u) {L k : ℕ} {p : Fin n → ℝ}
    (hb : log (1+n*u) ≤ 307200 * L * ((k:ℝ)+1) * u)
    (hc : L * (k+1) ≤ 3 * suppSize p) : Large u p := by
  have hc' : (L:ℝ) * (k+1) ≤ 3 * suppSize p := by exact_mod_cast hc
  exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hc' hu.le])

lemma large_trivial {u : ℝ} (hu : 0 < u) (hn : n ≤ 64) {p : Fin n → ℝ}
    (hp : p ∈ distSet (Fin n)) : Large u p := by
  have hs : 0 < suppSize p := positive_support_nonempty hp _ (small_iff.mpr le_rfl)
  exact large_of_count hu (small_dimension hu (show n ≤ 64*1 by omega) 0) (by omega)

/-- An isolated binary constant-sum game. If just one support is small,
the sum of best responses is at least 1 + b/2. -/
theorem single_game {h k : ℕ} (hh : 1 ≤ h) {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hk : k ≤ threshold h b) (hε : ε ≤ 1) (hr : 2*ε + 4*δ < (1-ε)*b) :
    ∃ A B : Local (Fin h) → Local (Fin h) → ℝ, WinLose A B ∧
      ∀ p q, HybridANE ε δ A B p q → k < suppSize p ∧ k < suppSize q := by
  have : NeZero h := ⟨by omega⟩
  obtain ⟨H,hH⟩ := hard_skew (Fin h) hb hb' (k := k) (by rwa [Fintype.card_fin])
  have hd := threat hH
  let D := cost H
  let A := fun i j => 1 + (-1) * D i j
  let B := fun j i => D i j
  refine ⟨A,B,fun i j => ?_,fun p q he => ?_⟩
  · rcases hd.bit i j with ht | ht <;> norm_num [A,B,D,ht]
  have hv : vals A q = fun i => 1 + (-1) * vals D q i :=
    funext fun i => avg_affine he.2.1 _ _ (D i)
  have heq : avg p (vals A q) = 1 + (-1) * avg q (vals B p) := by
    rw [hv, avg_affine he.1, avg_swap p q D]
  have bound (z z' : ℝ) (hz : z = 0 ∨ (z = b ∧ Small k p))
      (hz' : z' = 0 ∨ (z' = b ∧ Small k q)) : z + z' < b := by
    obtain ⟨i,hi⟩ := (hd.move q he.2.1 _ hz').1
    obtain ⟨j,hj⟩ := (hd.move p he.1 _ hz).2
    have hg := he.2.2.1 i
    rw [heq,hv] at hg
    change vals D q i ≤ _ at hi
    change _ ≤ vals B p j at hj
    have hresp : 1 + (z + z')/2 ≤ (1 + (-1) * vals D q i) + vals B p j := by
      linarith only [hi,hj]
    by_contra! h
    linarith only [hg, he.2.2.2 j, hr, mul_le_mul_of_nonneg_left hresp (sub_nonneg.mpr hε),
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hε)]
  constructor
  · by_contra! ht
    linarith only [bound b 0 (.inr ⟨rfl,small_iff.mpr ht⟩) (.inl rfl)]
  · by_contra! ht
    linarith only [bound 0 b (.inl rfl) (.inr ⟨rfl,small_iff.mpr ht⟩)]

private lemma pad {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {A B : I → I → ℝ} {u : ℝ} {L k : ℕ} (hu : 0 < u)
    (hdim : Fintype.card I ≤ n) (hAB : WinLose A B)
    (hsize : log (1+n*u) ≤ 307200 * L * ((k:ℝ)+1) * u)
    (hard : ∀ p q, HybridANE ε δ A B p q →
      L * (k+1) ≤ 3 * suppSize p ∧ L * (k+1) ≤ 3 * suppSize q) :
    ∃ A B : Fin n → Fin n → ℝ, WinLose A B ∧
      ∀ p q, HybridANE ε δ A B p q → Large u p ∧ Large u q := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (hdim.trans_eq (Fintype.card_fin n).symm)
  let e := Function.invFun f
  have hsurj : Function.Surjective e := Function.invFun_surjective f.injective
  refine ⟨copy e A, copy e B, fun i j => hAB _ _,?_⟩
  intro p q he
  obtain ⟨hp,hq⟩ := hard _ _ (decode hsurj he)
  exact ⟨large_of_count hu hsize (hp.trans (Nat.mul_le_mul_left _ (count e _))),
    large_of_count hu hsize (hq.trans (Nat.mul_le_mul_left _ (count e _)))⟩

private lemma threshold_nonneg (h : ℕ) (b : ℝ) : 0 ≤ threshold h b := by
  have hh : 0 ≤ log (1+h*b^2) := log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold threshold; positivity

theorem binary_with_slack (hn : 0 < n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hr : 0 < ε+δ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ (ε+δ)/n)
    (hr' : 3*ε+4*(δ+γ) < 1) :
    ∃ A B : Fin n → Fin n → ℝ, WinLose A B ∧
      ∀ p q, HybridANE ε (δ+γ) A B p q →
        Large (hybridScale ε δ) p ∧ Large (hybridScale ε δ) q := by
  let r := ε + δ
  let u := hybridScale ε δ
  have hu : r^3 ≤ u := le_max_left _ _
  have hu' : u ≤ r^2 := by
    refine max_le ?_ ?_
    · have h : r ≤ 1 := by unfold r; linarith
      exact pow_le_pow_of_le_one hr.le h (by decide : 2 ≤ 3)
    · rw [sq]
      exact mul_le_mul_of_nonneg_left (by unfold r; linarith) hr.le
  have hu0 : 0 < u := lt_of_lt_of_le (pow_pos hr _) hu
  by_cases hn' : 64 ≤ n
  · by_cases hlarge : 64*u ≤ r^2
    · obtain ⟨L,hL,hLn,htL,hl,ha⟩ := choose_groups hn' hr hu hlarge
      obtain ⟨h,hh,hm,hM⟩ := choose_inner (L := L) (n := n) (by omega) (by omega)
      have : NeZero L := ⟨by omega⟩
      have : NeZero h := ⟨by omega⟩
      let b := 10*r
      let k := ⌊threshold h b⌋₊
      have hb : 0 < b := by unfold b r; positivity
      have hb' : b < 1 := by
        have hL' : 2 ≤ (L:ℝ) := by exact_mod_cast hL
        unfold b
        linarith only [htL, mul_le_mul_of_nonneg_left hL' (show 0 ≤ r from hr.le)]
      have hg := error_slack hLn hr hδ rfl (le_max_right _ _) hl hγ'
      obtain ⟨A,B,hAB,hard⟩ := family hL hh hr htL hb'
        (k := k) (Nat.floor_le (threshold_nonneg h b)) hε (add_nonneg hδ hγ) hg
      have hdim : Fintype.card (Action L h) ≤ n := by
        simp only [Action, Local, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        convert hm using 1
        ring
      have h1 : 4*(L:ℝ)*u ≤ b^2 := by
        unfold b; linarith only [hl,sq_nonneg r]
      have h2 : n ≤ 64*L ∨ b^2 ≤ 4800*(L:ℝ)*u :=
        ha.imp_right fun h => by unfold b; linarith only [h]
      have hsize := comparison hb hu0 hM h1 h2 (k := k) (Nat.lt_floor_add_one _).le
      exact pad hu0 hdim hAB hsize hard
    · obtain ⟨b,hb,hb5,hb',hgap⟩ := Binary.choose_bias hn' hε hδ hr rfl hγ hγ' hr'
      obtain ⟨h,hh,hm,hM⟩ := choose_inner (L := 1) (n := n) le_rfl (by omega)
      have : NeZero h := ⟨by omega⟩
      let k := ⌊threshold h b⌋₊
      have hb0 : 0 < b := by linarith only [hr,hb]
      obtain ⟨A,B,hAB,hard⟩ := single_game hh hb0 hb' (k := k)
        (Nat.floor_le (threshold_nonneg h b)) (by linarith : ε ≤ 1) hgap
      have hdim : Fintype.card (Local (Fin h)) ≤ n := by
        simp only [Local,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
        omega
      have h1 : 4*((1:ℕ):ℝ)*u ≤ b^2 := by
        push_cast
        linarith only [hu', pow_le_pow_left₀ (by positivity) hb 2]
      have h2 : b^2 ≤ 4800*((1:ℕ):ℝ)*u := by
        push_cast
        linarith only [hu0,hlarge,pow_le_pow_left₀ hb0.le hb5 2]
      have hsize := comparison hb0 hu0 hM h1 (.inr h2) (k := k) (Nat.lt_floor_add_one _).le
      refine pad hu0 hdim hAB hsize ?_
      intro p q he
      obtain ⟨hp,hq⟩ := hard p q he
      constructor <;> omega
  · refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => by simp,?_⟩
    exact fun _ _ he => ⟨large_trivial hu0 (by omega) he.1,large_trivial hu0 (by omega) he.2.1⟩

theorem sharp_hybrid_lower (hn : 0 < n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hr : 0 < ε+δ) (hr' : 3*ε+4*δ < 1) :
    ∃ A B : Fin n → Fin n → ℝ, WinLose A B ∧
      ∀ p q, HybridANE ε δ A B p q →
        Large (hybridScale ε δ) p ∧ Large (hybridScale ε δ) q := by
  simpa only [add_zero] using binary_with_slack hn hε hδ hr (γ := 0) le_rfl
    (by positivity) (by simpa using hr')

theorem sharp_relative_lower (hn : 0 < n) (hε : 0 < ε) (hε' : ε < 1/3) :
    ∃ A B : Fin n → Fin n → ℝ, WinLose A B ∧
      ∀ p q, RelativeANE ε A B p q → Large (ε^3) p ∧ Large (ε^3) q := by
  obtain ⟨A,B,hAB,h⟩ := sharp_hybrid_lower hn hε.le le_rfl (by simpa using hε) (by linarith)
  refine ⟨A,B,hAB,fun p q he => ?_⟩
  have hh : HybridANE ε 0 A B p q := by
    simpa only [HybridANE, HybridGood, add_zero, RelativeANE, Good] using he
  simpa only [hybridScale,add_zero,mul_zero,max_eq_left (pow_pos hε 3).le] using h p q hh

lemma lift_with_slack {m : ℕ} {A : Fin n → Fin n → ℝ} {p q : Fin n → ℝ} (hn : 0 < m)
    (hp : p ∈ distSet (Fin n)) (hq : q ∈ distSet (Fin n))
    (h : HybridGood ε δ (withFloor (1/(m+1)) A) p q) :
    HybridGood ε (δ+(ε+δ)/m) A p q := by
  let f : ℝ := 1/(m+1)
  have hn' : 0 < (m:ℝ) := by exact_mod_cast hn
  have hf : f < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : ε*f + δ = (1-f)*(δ+(ε+δ)/m) := by unfold f; field_simp; ring
  unfold HybridGood at h
  rw [vals_withFloor hq, avg_affine hp] at h
  intro i
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hf)
  unfold f at he ⊢
  linarith only [h i,he]

theorem sharp_positive_lower {m : ℕ} (hn : 0 < n) (hm : n ≤ m) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hr : 0 < ε+δ) (hr' : 3*ε + 4*(δ+(ε+δ)/m) < 1) :
    ∃ A B : Fin n → Fin n → ℝ,
      (∀ i j, (A i j = 1/(m+1) ∨ A i j = 1) ∧ (B j i = 1/(m+1) ∨ B j i = 1)) ∧
      ∀ p q, HybridANE ε δ A B p q →
        Large (hybridScale ε δ) p ∧ Large (hybridScale ε δ) q := by
  have hmn : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨A,B,hAB,h⟩ := binary_with_slack hn hε hδ hr (γ := (ε+δ)/m) (by positivity)
    (div_le_div_of_nonneg_left hr.le hn' hmn) hr'
  refine ⟨withFloor (1/(m+1)) A,withFloor (1/(m+1)) B,?_,?_⟩
  · intro i j
    obtain ⟨hA,hB,_⟩ := hAB i j
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [withFloor,hA,hB]
  · intro p q he
    exact h p q ⟨he.1, he.2.1, lift_with_slack (hn.trans_le hm) he.1 he.2.1 he.2.2.1,
      lift_with_slack (hn.trans_le hm) he.2.1 he.1 he.2.2.2⟩

end Lemmata.RelativeNash
