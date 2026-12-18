module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Circuit
public import Mathlib

/-!
# One input bit and six proof bits (Theorem 2.1 of the companion paper)

The tests of the readout read the input bit at their mark and six proof bits. We record this
structure through the proximity theorem for presentations and the circuit corollary.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset

namespace Paper
open LPPCP LPPCP.Near

/-- A seven-bit test reads one input bit, at its first query, and six proof bits. -/
def OneSix {M p : ℕ} (T : LocalTest M p 7) : Prop :=
  (∃ j, T.addr 0 = .inl j) ∧ ∀ k : Fin 6, ∃ l, T.addr k.succ = .inr l

lemma testAt_oneSix {M : ℕ} (S : Marked M) (j : S.E → Fin M) (e : S.E) :
    OneSix (S.testAt j e) := by
  classical
  exact ⟨⟨j e, rfl⟩, fun k => ⟨Fintype.equivFin S.X (S.T.query e k), rfl⟩⟩

/-- `Marked.readout`, with the structure of the tests. -/
lemma readout_split {M : ℕ} (S : Marked M) (hm : 0 < M) :
    ∃ T : Fin S.r → LocalTest M S.p 7,
    (∀ a, Good S.T a → ∃ π, ∀ i, (T i).reject (S.word a) π = false) ∧
    (∀ z π, err S.T (S.unpack π) ≤ localRejection T z π ∧
      dist z (S.word (S.unpack π)) / M ≤ 20 * localRejection T z π) ∧
    ∀ i, OneSix (T i) := by
  classical
  let j := Function.extend S.tag (fun i => i.1) (fun _ => (⟨0,hm⟩ : Fin M))
  have hj (i : Tags M S.k) : j (S.tag i) = i.1 := S.tag.injective.extend_apply _ _ _
  let T := S.testAt j
  refine ⟨T ∘ (Fintype.equivFin S.E).symm, ?_, ?_, fun i => testAt_oneSix S j _⟩
  · intro a ha
    let π : Cube S.p := a ∘ (Fintype.equivFin S.X).symm
    have he : S.unpack π = a := by funext x; simp [Marked.unpack, π]
    refine ⟨π, fun i => ?_⟩
    apply (S.local_iff j _ _ π).mpr
    rw [he]; exact ⟨ha _, fun h => by rw [h]; rfl⟩
  intro z π
  rw [S.avg_count]
  let a := S.unpack π
  let B := univ.filter (fun e => (T e).reject z π = true)
  have hbad (e) (h : e ∉ B) := (S.local_iff j e z π).mp (by simpa [B, T] using h)
  constructor
  · have hs : rejectedEvents S.T a ⊆ B := by
      intro e he; by_contra hb
      exact Bool.false_ne_true ((mem_filter.mp he).2.symm.trans (hbad e hb).1)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  have hl : diff z (S.word a) * S.k ≤ B.card := by
    rw [← Fintype.card_fin S.k, ← diff_prod]
    apply card_le_card_of_injOn S.tag _ S.tag.injective.injOn
    intro i hi; by_contra h
    have he := (hbad (S.tag i) h).2
    rw [hj, S.marked] at he
    exact (mem_filter.mp hi).2 (he rfl)
  rw [dist_diff, ← mul_div_assoc]
  have hr := hm.trans_le S.enough
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < M) (by exact_mod_cast hr : (0:ℝ) < S.r)).mpr
  have hn : diff z (S.word a) * S.r ≤ 20 * B.card * M := by
    apply le_trans (Nat.mul_le_mul_left _ S.density)
    nlinarith only [Nat.mul_le_mul_right M hl]
  exact_mod_cast hn

/-- `Near.presentation_pcpp`, with the structure of the tests. -/
theorem presentation_pcpp_split : ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ {M : ℕ}, 0 < M → ∀ (P : Cube M → Prop) (S : Marked M), (∃ z, P z) → S.Describes P →
    ∃ (p R : ℕ) (T : Fin R → LocalTest M p 7), 0 < R ∧ p+R ≤ (2*S.size)^d ∧
      (∀ z, P z → ∃ π, ∀ i, (T i).reject z π = false) ∧
      (∀ z π, ∃ y, P y ∧ dist z y / M ≤ C * localRejection T z π) ∧
      ∀ i, OneSix (T i) := by
  obtain ⟨d, B, c, hB, hc, h⟩ := stable
  refine ⟨d, 20+B+1/c, by positivity, ?_⟩
  intro M hm P S hne hS
  obtain ⟨R, hs, he, hd⟩ := h hm P S hS
  obtain ⟨T, ht, ht', hsplit⟩ := readout_split R hm
  refine ⟨R.p, R.r, T, hm.trans_le R.enough, by rw [add_comm]; exact hs, ?_, ?_, hsplit⟩
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := he z hz
    exact ht b hb
  intro z π
  obtain ⟨her, hw⟩ := ht' z π
  have hn := (err_nn _ _).trans her
  rcases lt_or_ge (err R.T (R.unpack π)) c with hl | hl
  · obtain ⟨y, hy, hy'⟩ := hd _ hl
    refine ⟨y, hy, ?_⟩
    have htri := div_le_div_of_nonneg_right (dist_triangle z (R.word (R.unpack π)) y)
      (by positivity : (0:ℝ) ≤ M)
    rw [add_div] at htri
    linarith only [htri, hw, hy', mul_le_mul_of_nonneg_left her hB.le,
      mul_nonneg (by positivity : 0 ≤ 1/c) hn]
  · obtain ⟨y, hy⟩ := hne
    refine ⟨y, hy, ((div_le_one (by positivity : (0:ℝ) < M)).mpr (dist_le z y)).trans ?_⟩
    have ht₀ := mul_le_mul_of_nonneg_left (hl.trans her) (by positivity : 0 ≤ 1/c)
    rw [one_div, inv_mul_cancel₀ hc.ne'] at ht₀
    rw [one_div]; nlinarith only [ht₀, mul_nonneg (by positivity : 0 ≤ 20+B) hn]

/-- **Theorem 2.1 of the companion paper (proximity input).** There are absolute `t` and
`σ > 0` such that for every circuit `C` with `M ≥ 1` input bits, `w` witness bits and `K` gates
there is a list of `R ≥ 1` equiprobable tests on an input `z` and `p` proof bits,
`p + R ≤ (M+w+K+1)^t`, each reading one input bit and six proof bits (`OneSix`), such that every
`z` accepted by `C` has a proof passing all tests, and for every `z`, `π` and `δ ≤ 1` with
`ham(z, y) ≥ δ M` for all `y` accepted by `C`, at least the fraction `σ δ` of the tests fail. -/
theorem circuit_pcpp_split : ∃ (t : ℕ) (σ : ℝ), 0 < σ ∧
    ∀ {M w K : ℕ}, 0 < M → ∀ C : Circuit M w K,
    ∃ (p R : ℕ) (T : Fin R → LocalTest M p 7), 0 < R ∧ p+R ≤ (M+w+K+1)^t ∧
      (∀ i, OneSix (T i)) ∧
      (∀ z u, C.reject z u = false → ∃ π, ∀ i, (T i).reject z π = false) ∧
      ∀ z π (δ : ℝ), δ ≤ 1 → (∀ y u, C.reject y u = false → δ ≤ dist z y / M) →
        σ * δ ≤ localRejection T z π := by
  obtain ⟨d, B, hB, h⟩ := presentation_pcpp_split
  refine ⟨4*d+1, 1/(B+1), by positivity, ?_⟩
  intro M w K hm C
  have hb : 2 ≤ M+w+K+1 := by omega
  by_cases hn : ∃ z u, C.reject z u = false
  · obtain ⟨p, R, T, hR, hs, he, hd, hsplit⟩ := h hm _ _ hn (Near.Gates.describes C hm)
    have hsz : (2*(Near.Gates.system C hm).size)^d ≤ (M+w+K+1)^(4*d+1) := by
      calc (2*(Near.Gates.system C hm).size)^d ≤ ((M+w+K+1)^4)^d :=
            Nat.pow_le_pow_left (Near.Gates.size C hm) _
        _ = (M+w+K+1)^(4*d) := by rw [← pow_mul]
        _ ≤ (M+w+K+1)^(4*d+1) := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨p, R, T, hR, hs.trans hsz, hsplit, fun z u hu => he z ⟨u, hu⟩, ?_⟩
    intro z π δ _ hδ
    obtain ⟨y, ⟨u, hu⟩, hy⟩ := hd z π
    have ht : 0 ≤ localRejection T z π :=
      div_nonneg (Finset.sum_nonneg fun _ _ => val_nn _) (by positivity)
    rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < B+1)]
    linarith only [ht, hy, hδ y u hu]
  · -- an empty language: one test that always fails
    let T : Fin 1 → LocalTest M 1 7 :=
      fun _ => ⟨Fin.cons (.inl ⟨0, hm⟩) (fun _ => .inr 0), fun _ => false⟩
    have hsz : 1 + 1 ≤ (M+w+K+1)^(4*d+1) :=
      le_trans hb (Nat.le_self_pow (by omega) _)
    refine ⟨1, 1, T, by decide, hsz, fun i => ⟨⟨⟨0, hm⟩, rfl⟩, fun k => ⟨0, rfl⟩⟩,
      fun z u hu => (hn ⟨z, u, hu⟩).elim, ?_⟩
    intro z π δ hδ _
    have ht : localRejection T z π = 1 := by
      simp [T, localRejection, LocalTest.reject, LPPCP.val]
    rw [ht, one_div, inv_mul_le_iff₀ (by positivity : 0 < B+1)]; linarith

end Paper

end Lemmata.BoundedIndependence
