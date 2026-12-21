module

public import Lemmata.RelativeNash.Lower

@[expose] public section

/-!
The binary family with its integer group and sign dimensions. Hybrid error
is charged directly against the two maximum masses. No separate WSNE or
support assumption is used in the reduction.
-/

noncomputable section
namespace Lemmata.RelativeNash.Binary
open Blocks Scaling

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [Nonempty I] [Nonempty J]

theorem from_hybrid {D : J → J → ℝ} {k : ℕ} {b t ε δ : ℝ} {next : I → I}
    {p q : I × J → ℝ} (hD : Threat D k b) (hb : b = 10*t)
    (hn : Function.Surjective next) (horbit : ∀ i j, ∃ l : ℕ, next^[l] i = j)
    (ht : 0 < t) (htL : t*Fintype.card I ≤ 1/32)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hE : ε + δ*Fintype.card I ≤ 17/16*t)
    (he : HybridANE ε δ (row I D) (col next D) p q) :
    Fintype.card I * (k+1) ≤ 3 * suppSize p ∧ Fintype.card I * (k+1) ≤ 3 * suppSize q := by
  obtain ⟨a,u,hp⟩ := factor he.1
  obtain ⟨c,v,hq⟩ := factor he.2.1
  obtain ⟨P,hP,hLP,hP₁,hP₂⟩ := extremes hp.outer
  obtain ⟨Q,hQ,hLQ,hQ₁,hQ₂⟩ := extremes hq.outer
  obtain ⟨V,hV',hV⟩ := attained (vals (row I D) q)
  obtain ⟨W,hW',hW⟩ := attained (vals (col next D) p)
  refine from_regret hD hb hp hq hn horbit ht htL hε hδ hE hP hLP hP₁ hP₂ hQ hLQ hQ₁ hQ₂
    hV hV' hW hW' ?_ ?_
  · obtain ⟨i,rfl⟩ := hV'
    linarith only [he.2.2.1 i]
  · obtain ⟨j,rfl⟩ := hW'
    linarith only [he.2.2.2 j]

open Fin.CommRing in
lemma single_cycle (L : ℕ) (hL : 2 ≤ L) :
    ∃ next : Fin L → Fin L, (∀ i, next i ≠ i) ∧ Function.Surjective next ∧
      ∀ i j, ∃ l : ℕ, next^[l] i = j := by
  have : NeZero L := ⟨by omega⟩
  let next : Fin L → Fin L := fun i => i + 1
  refine ⟨next, ?_, ?_, ?_⟩
  · have h : (1 : Fin L) ≠ 0 := by
      rw [← Nat.cast_one (R := Fin L), Fin.natCast_eq_mk (show 1 < L by omega)]
      exact fun he => Nat.one_ne_zero (congrArg Fin.val he)
    intro i he
    exact h (add_left_cancel (a := i) (he.trans (add_zero _).symm))
  · exact fun i => ⟨i-1, sub_add_cancel _ _⟩
  · intro i j
    have hh (l : ℕ) : next^[l] i = i + (l : Fin L) := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc]
    refine ⟨(j-i).val,?_⟩
    rw [hh, Fin.natCast_eq_mk (j-i).isLt]
    change i + (j-i) = j
    rw [add_comm, sub_add_cancel]

abbrev Action (L h : ℕ) := Fin L × Local (Fin h)

theorem family {L h k : ℕ} (hL : 2 ≤ L) (hh : 1 ≤ h) {t ε δ : ℝ}
    (ht : 0 < t) (htL : t*L ≤ 1/32) (hb : 10*t < 1)
    (hk : k ≤ threshold h (10*t)) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hE : ε + δ*L ≤ 17/16*t) :
    ∃ A B : Action L h → Action L h → ℝ, WinLose A B ∧
      ∀ p q, HybridANE ε δ A B p q →
        L * (k+1) ≤ 3 * suppSize p ∧ L * (k+1) ≤ 3 * suppSize q := by
  have : NeZero L := ⟨by omega⟩
  have : NeZero h := ⟨by omega⟩
  obtain ⟨next,hn,hs,ho⟩ := single_cycle L hL
  obtain ⟨H,hH⟩ := hard_skew (Fin h) (by positivity : 0 < 10*t) hb
    (k := k) (by rwa [Fintype.card_fin])
  have hd := threat hH
  refine ⟨row (Fin L) (cost H), col next (cost H), win_lose hd hn,?_⟩
  intro p q he
  simpa only [Fintype.card_fin] using from_hybrid hd rfl hs ho ht
    (by rwa [Fintype.card_fin]) hε hδ (by rwa [Fintype.card_fin]) he

end Lemmata.RelativeNash.Binary
