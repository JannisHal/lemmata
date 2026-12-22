module

public import Lemmata.TspBounds.Intervals.Optimal

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A description consists of the starting bit of each path, the flags,
and the changes along each path. The row set need not be independent. -/

namespace Intervals
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.Paired

lemma weight {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) (f : I → Bool)
    (h : ∀ i, i ∈ s ↔ f i = true) :
    (∏ i, wt (f i)) = 41^(Fintype.card I - s.card) * 6^s.card := by
  have he : (∏ i ∈ s, wt (f i)) = 6^s.card := by
    simpa using prod_congr (s₁ := s) (f := fun i => wt (f i)) (g := fun _ => 6)
      rfl (fun i hi => by simp [wt, (h i).mp hi])
  have hn : (∏ i ∈ sᶜ, wt (f i)) = 41^(sᶜ.card) := by
    simpa using prod_congr (s₁ := sᶜ) (f := fun i => wt (f i)) (g := fun _ => 41)
      rfl (fun i hi => by simp [wt, show f i ≠ true from fun h' => mem_compl.mp hi ((h i).mpr h')])
  rw [← prod_mul_prod_compl s, he, hn, card_compl, mul_comm]

lemma monotone_weight (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    41^(n-b) * 6^b ≤ 41^(n-a) * 6^a := by
  rw [show n-a = n-b+(b-a) by omega, pow_add, mul_assoc]
  have h := Nat.pow_le_pow_left (show 6 ≤ 41 by decide) (b-a)
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [← pow_add, Nat.sub_add_cancel hab]

namespace Lines
variable {J U X : Type} [DecidableEq U] {l : ℕ}
    {P : Plan J (Switch U l) X} (L : Lines P)
    [Fintype J] [DecidableEq J] [Fintype U]

def description (P : Plan J (Switch U l) X) (w : (J → Bool) → Switch U l → Bool)
    (b : J → Bool) : Codes J U l :=
  (fun v => if h : 0 < l then w b (v,⟨0,h⟩) else false,
    flags P b (w b), fun c u => breaks (line (w b) (c,u)))

include L in
lemma injective (w : (J → Bool) → Switch U l → Bool) :
    Function.Injective (description P w) := by
  intro b d h
  obtain ⟨hi,hf⟩ := Prod.mk.inj h
  obtain ⟨hr,hm⟩ := Prod.mk.inj hf
  have hw : w b = w d := by
    apply P.O.decode
    · ext i
      by_cases hp : i ∈ P.O.heads
      · have hk := Layered.prior_eq i.2
        have hprev := (P.O.mem_heads i).mp hp
        rw [L.prev] at hprev
        have hi0 := hk.mp (congrArg Prod.snd hprev)
        have hh : 0 < l := by omega
        have he := congrFun hi i.1
        simp only [dite_eq_left hh, show (⟨0,hh⟩ : Fin l) = i.2 from Fin.ext hi0.symm] at he
        simp [Order.initial, hp, he]
      · simp [Order.initial, hp]
    · ext i
      rw [L.broke_at, L.broke_at]
      exact iff_of_eq (congrArg (· = true) (congrFun (congrFun (congrFun hm i.1.1) i.1.2) i.2))
  have hg : P.G.flags b (w b) = P.G.flags d (w d) := by
    ext j
    have := congrFun hr j
    simp [flags] at this
    simpa using not_congr this
  rw [hw] at hg
  exact P.G.same_target hg

lemma value (w : (J → Bool) → Switch U l → Bool) (b : J → Bool) (h : Best P b (w b)) :
    L.layout.tally (description P w b) =
    41^(Fintype.card J + Fintype.card (Switch U l) - P.G.score P.O b (w b)) *
      6^P.G.score P.O b (w b) := by
  let f := flags P b (w b)
  let t (i : Switch U l) := breaks (line (w b) i.1) i.2
  have he : L.layout.tally (description P w b) = (∏ j, wt (f j)) * ∏ i, wt (t i) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    apply congrArg ((∏ j, wt (f j)) * ·)
    exact prod_congr rfl fun c _ => prod_congr rfl fun u _ => count_marks (L.legal h c u)
  rw [he, weight (P.G.flags b (w b)) f (by intro j; simp [f, flags]),
      weight (P.O.marks (w b)) t (L.broke_at (w b)), mul_mul_mul_comm, ← pow_add, ← pow_add]
  have h1 := card_le_univ (P.G.flags b (w b))
  have h2 := card_le_univ (P.O.marks (w b))
  unfold Cubic.score
  congr 2
  omega

include L in
theorem missing {r : ℕ} (hr : r ≤ Fintype.card J + Fintype.card (Switch U l))
    (hpow : 2^(3*Fintype.card U) * (2 * 202118086^l)^Fintype.card U <
      2^Fintype.card J * (41^(Fintype.card J + Fintype.card (Switch U l) - r) * 6^r)) :
    ∃ b, ∀ w, r < P.G.score P.O b w := by
  by_contra! h
  choose w hw using best P
  have lower : (∑ _ : J → Bool, 41^(Fintype.card J + Fintype.card (Switch U l) - r) * 6^r)
      ≤ ∑ b, L.layout.tally (description P w b) := by
    refine sum_le_sum fun b _ => ?_
    rw [L.value w b (hw b)]
    obtain ⟨v,hv⟩ := h b
    exact monotone_weight _ _ _ (((hw b v).1).trans hv) hr
  rw [← sum_image (L.injective w).injOn] at lower
  have hub := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image (description P w)))
    (f := L.layout.tally) (fun _ _ _ => Nat.zero_le _)
  have := lower.trans (hub.trans L.layout.upper)
  exact (not_le_of_gt hpow) (by simpa using this)

end Lines

set_option exponentiation.threshold 1200000 in
theorem power : (4:ℕ) * 202118086^250000 < 2^500000 * 41^1142057 * 6^107943 := by
  decide +kernel

theorem separation {u : ℕ} (hu : 0 < u) :
    2^(3*u) * (2 * 202118086^500000)^u <
      2^(1000000*u) * (41^(1000000*u + 1500000*u - 215886*u) * 6^(215886*u)) := by
  have h := Nat.pow_lt_pow_left power (show 2*u ≠ 0 by omega)
  rw [mul_pow,mul_pow,mul_pow,show (4:ℕ) = 2^2 by decide] at h
  rw [mul_pow, ← mul_assoc, ← pow_add, ← mul_assoc,
    show 1000000*u+1500000*u-215886*u = 2284114*u by omega]
  simp only [← pow_mul] at h ⊢
  convert h using 1 <;> ring_nf

end Intervals
