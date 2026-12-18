module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Readout

/-! Prefix accumulators give a quadratic-size presentation of at most `M`
parities. The seed needs only exact verification, not a local testability gap. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near.Seed
variable {M : ℕ} (H : Finset (Mask M))

abbrev Addr := Fin M ⊕ (↥H × Fin (M+1))
abbrev Events := (↥H × (Unit ⊕ Fin M ⊕ Unit)) ⊕ Tags M (M+2)

def takeMask (S : Mask M) (i : Fin (M+1)) := S.filter fun j => j.val < i.val

@[simp] lemma first (S : Mask M) : takeMask S 0 = ∅ := by simp [takeMask]
@[simp] lemma last (S : Mask M) : takeMask S (Fin.last M) = S := by
  ext j; simp [takeMask]

lemma update (S : Mask M) (i : Fin M) (z : Cube M) :
    parity (takeMask S i.succ) z =
      if i ∈ S then z i ^^ parity (takeMask S i.castSucc) z else parity (takeMask S i.castSucc) z := by
  by_cases hi : i ∈ S
  · have he : takeMask S i.succ = insert i (takeMask S i.castSucc) := by
      ext j; simp only [takeMask,mem_filter,mem_insert,Fin.val_succ,Fin.val_castSucc]
      by_cases hj : j = i
      · subst j; simp [hi]
      have hn : j.val ≠ i.val := mt Fin.ext hj
      simp only [hj,false_or]; exact and_congr_right fun _ => by omega
    rw [he,parity_insert (by simp [takeMask]),ite_eq_left hi]
  · have he : takeMask S i.succ = takeMask S i.castSucc := by
      ext j; simp only [takeMask,mem_filter,Fin.val_succ,Fin.val_castSucc]
      apply and_congr_right; intro hj
      have hn : j.val ≠ i.val := fun h => hi (Fin.ext h ▸ hj)
      omega
    rw [he,ite_eq_right hi]

def zero (x : Addr H) : Row (Addr H) := .three x x x (fun b _ _ => !b)

def row : Events H → Row (Addr H)
  | .inl (s,.inl _) => zero H (.inr (s,0))
  | .inl (s,.inr (.inl i)) => .three (.inl i) (.inr (s,i.castSucc)) (.inr (s,i.succ))
      fun b u v => decide (v = if i ∈ s.val then b ^^ u else u)
  | .inl (s,.inr (.inr _)) => zero H (.inr (s,Fin.last M))
  | .inr i => ⟨fun _ => .inl i.1,fun _ => true⟩

lemma complete (z : Cube M) (hz : passes H z) :
    ∃ a, Good (rowTest (row H)) a ∧ ∀ i, a (.inl i) = z i := by
  let a : Addr H → Bool := Sum.elim z (fun p => parity (takeMask p.1.val p.2) z)
  refine ⟨a,?_,fun _ => rfl⟩
  change ∀ e, (row H e).eval a = true
  rintro (⟨s,_|i|_⟩|i)
  · simp [row,zero,a]
  · simp [row,a,update]
  · simp [row,zero,a,hz s.val s.property]
  · rfl

lemma sound (a : Addr H → Bool) (ha : Good (rowTest (row H)) a) : passes H (a ∘ Sum.inl) := by
  change ∀ e, (row H e).eval a = true at ha
  intro S hS
  let s : ↥H := ⟨S,hS⟩
  have he (j : Fin (M+1)) : a (.inr (s,j)) = parity (takeMask S j) (a ∘ Sum.inl) := by
    induction j using Fin.induction with
    | zero => simpa [row,zero] using ha (.inl (s,.inl ()))
    | succ i ih =>
      rw [update,← ih]
      simpa [row] using ha (.inl (s,.inr (.inl i)))
  have hl := he (Fin.last M)
  rw [last] at hl
  rw [← hl]; simpa [row,zero] using ha (.inl (s,.inr (.inr ())))

lemma size_events (hH : H.card ≤ M) : Fintype.card (Events H) ≤ 2 * (M*(M+2)) := by
  simp only [Events,Tags,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
    Fintype.card_unit]
  nlinarith

def system (hH : H.card ≤ M) : Marked M where
  X := Addr H
  E := Events H
  T := rowTest (row H)
  pin := Sum.inl
  k := M + 2
  pos := by omega
  tag := ⟨Sum.inr,Sum.inr_injective⟩
  marked _ := rfl
  density := (size_events H hH).trans (Nat.mul_le_mul_right _ (by decide))

theorem describes (hH : H.card ≤ M) : (system H hH).Describes (passes H) := by
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,ha'⟩ := complete H z hz
    exact ⟨a,ha,funext ha'⟩
  · rintro ⟨a,ha,rfl⟩; exact sound H a ha

lemma size (hm : 0 < M) (hH : H.card ≤ M) : 2 * (system H hH).size ≤ (M+1)^5 := by
  change 2 * (Fintype.card (Events H) + Fintype.card (Addr H)) ≤ _
  have hb : Fintype.card (Addr H) ≤ M*(M+2) := by
    simp only [Addr,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
    nlinarith
  have h : 6 ≤ (M+1)^3 := le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _)
  have he := Nat.mul_le_mul h (show M*(M+2) ≤ (M+1)^2 by nlinarith)
  nlinarith only [size_events H hH,hb,he]
end LPPCP.Near.Seed
