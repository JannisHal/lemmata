module

public import Lemmata.BoundedIndependence.HighRate.Grid
public import Mathlib

/-!
# Lemma D.3 of the main paper (center caps)

For a system of centers with caps (`SplitMatroid.Rules`, with the separation condition of the
centers) and some base, the realized matroid has exactly the capped sets as independent sets and
the capped sets of full size as bases, and for every center `A_x` with `cap x ≤ |A_x|` and
`cap x ≤ rank`, the largest intersection of an independent set or a base with `A_x` is `cap x`,
and the smallest number of elements of a base outside `A_x` is `rank - cap x`. For the grid
matroids of Appendix D (`HighRate.matroid`) the rank is `m = K L` and the caps are `m - d`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset FixedHost.Rank.SplitMatroid

namespace Paper.Caps

variable {E X : Type} [DecidableEq E] [Fintype E]

/-- **Lemma D.3, general form.** -/
theorem center_caps (G : Rules E X) (h : ∃ B, G.Base B) :
    (∀ I : Finset E, (G.realize h).Indep ↑I ↔ G.Indep I) ∧
    (∀ B : Finset E, (G.realize h).IsBase ↑B ↔ G.Base B) ∧
    (∀ B : Finset E, G.Base B → B.card = G.rank) ∧
    ∀ x, G.cap x ≤ (G.flat x).card → G.cap x ≤ G.rank →
      (∀ I, G.Indep I → (I ∩ G.flat x).card ≤ G.cap x) ∧
      (∃ B, G.Base B ∧ (B ∩ G.flat x).card = G.cap x) ∧
      (∀ B, G.Base B → G.rank - G.cap x ≤ (B \ G.flat x).card) ∧
      (∃ B, G.Base B ∧ (B \ G.flat x).card = G.rank - G.cap x) := by
  have hind (I : Finset E) : (G.realize h).Indep ↑I ↔ G.Indep I := by
    constructor
    · rintro ⟨B, hB, hIB⟩
      have hfin : B.Finite := Set.toFinite B
      obtain ⟨B', rfl⟩ : ∃ B' : Finset E, (↑B' : Set E) = B := ⟨hfin.toFinset, by simp⟩
      exact ((G.isBase h B').mp hB).indep.sub (by exact_mod_cast hIB)
    · intro hI
      obtain ⟨B, hB, hIB⟩ := Rules.full G hI h
      exact ⟨↑B, (G.isBase h B).mpr hB, by exact_mod_cast hIB⟩
  refine ⟨hind, G.isBase h, fun B hB => hB.1, fun x hcap hcr => ?_⟩
  -- a cap-sized part of the center is independent and extends to a base
  obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq hcap
  have hT : G.Indep T := by
    refine ⟨hTc ▸ hcr, fun y => ?_⟩
    by_cases hy : y = x
    · subst hy
      rw [inter_eq_left.mpr hTs, hTc]
    · have hsep := G.separate x y (Ne.symm hy)
      have h1 : (T ∩ G.flat y).card ≤ (G.flat x ∩ G.flat y).card :=
        card_le_card (inter_subset_inter_right hTs)
      omega
  obtain ⟨B, hB, hTB⟩ := Rules.full G hT h
  have hBx : (B ∩ G.flat x).card = G.cap x := by
    refine le_antisymm (hB.2 x) ?_
    rw [← hTc]
    exact card_le_card (subset_inter hTB hTs)
  have hsplit (B : Finset E) : (B ∩ G.flat x).card + (B \ G.flat x).card = B.card :=
    card_inter_add_card_sdiff B (G.flat x)
  refine ⟨fun I hI => hI.2 x, ⟨B, hB, hBx⟩, fun B' hB' => ?_, ⟨B, hB, ?_⟩⟩
  · have := hsplit B'
    have := hB'.2 x
    have := hB'.1
    omega
  · have := hsplit B
    have := hB.1
    omega

open scoped Classical in
/-- **Lemma D.3 of the main paper.** The grid system of centers is a matroid of rank `m = K L`
whose bases have `m` elements, and for every center `A_x`:
`max_I |I ∩ A_x| = max_B |B ∩ A_x| = m - d` and `min_B |B \ A_x| = d`. -/
theorem grid_caps {F : Type} [_root_.Field F] [Fintype F] {K L Q h : ℕ} (v : Fin K ≃ F)
    {k d : ℕ} {e : Fin K × Fin L × Fin Q ↪ E} {U : F → (Fin L → Fin Q)} {σ : FixedHost.Rank.Cube (Fin h) ≃ F}
    (hA : HighRate.Admissible K h k d U) :
    (∀ B : Finset E, (HighRate.matroid v (e := e) (σ := σ) hA).IsBase ↑B → B.card = K*L) ∧
    ∀ x : HighRate.rs v k,
      (∀ I : Finset E, (HighRate.matroid v (e := e) (σ := σ) hA).Indep ↑I →
        (I ∩ HighRate.center v (e := e) (U := U) (σ := σ) x).card ≤ K*L - d) ∧
      (∃ B : Finset E, (HighRate.matroid v (e := e) (σ := σ) hA).IsBase ↑B ∧
        (B ∩ HighRate.center v (e := e) (U := U) (σ := σ) x).card = K*L - d) ∧
      (∀ B : Finset E, (HighRate.matroid v (e := e) (σ := σ) hA).IsBase ↑B →
        d ≤ (B \ HighRate.center v (e := e) (U := U) (σ := σ) x).card) ∧
      (∃ B : Finset E, (HighRate.matroid v (e := e) (σ := σ) hA).IsBase ↑B ∧
        (B \ HighRate.center v (e := e) (U := U) (σ := σ) x).card = d) := by
  set G := HighRate.rules v (e := e) (σ := σ) hA
  obtain ⟨hind, hbase, hcard, hcen⟩ := center_caps G (HighRate.exists_base v hA)
  have hdm : d ≤ K*L := by
    have := hA.room
    have h1 : (K - k) * (L - h) ≤ K * L := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    omega
  have hrank : G.rank = K*L := rfl
  have hcap (x : HighRate.rs v k) : G.cap x = K*L - d := rfl
  have hflat (x : HighRate.rs v k) : (G.flat x).card = K*L := by
    show (HighRate.center v (e := e) (U := U) (σ := σ) x).card = K*L
    simp [HighRate.center]
  refine ⟨fun B hB => hcard B ((hbase B).mp hB), fun x => ?_⟩
  obtain ⟨h1, ⟨B, hB, hBx⟩, h3, ⟨B', hB', hB'x⟩⟩ :=
    hcen x (by rw [hcap, hflat]; omega) (by rw [hcap, hrank]; omega)
  refine ⟨fun I hI => (h1 I ((hind I).mp hI)).trans_eq (hcap x), ⟨B, (hbase B).mpr hB, hBx⟩,
    fun B₀ hB₀ => ?_, ⟨B', (hbase B').mpr hB', ?_⟩⟩
  · have := h3 B₀ ((hbase B₀).mp hB₀)
    rw [hrank, hcap] at this
    change d ≤ (B₀ \ G.flat x).card
    omega
  · change (B' \ G.flat x).card = d
    rw [hB'x, hrank, hcap]
    omega

end Paper.Caps

end Lemmata.BoundedIndependence
