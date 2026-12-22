module

public import Lemmata.TspBounds.Hamilton.Result

@[expose] public section

namespace Lemmata.TspBounds

/-! Pad a single 07 tie. The regular case uses a matching across two
equal halves and hence works at every sufficiently large even size. -/
noncomputable section
namespace Hamilton
open Finset Filter TspCount
set_option synthInstance.maxSize 512

def rowSize (regular : Bool) : ℕ := if regular then 36 else 24
def improvement (regular : Bool) : ℝ := if regular then 0.010570 else 0.015855

variable {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]

def padded (regular : Bool) (p : ℕ) (hp : regular = true → Even p) (a : Tie I) : Strip where
  k := (if regular then 2 else 0) + (if a = (Classical.arbitrary I,0) then p else 0)
  chords := if regular then 2 + (if a = (Classical.arbitrary I,0) then p/2 else 0) else 0
  halves := by
    cases regular
    · exact .inl rfl
    · have he := Nat.even_iff.mp (hp rfl)
      by_cases ha : a = (Classical.arbitrary I,0) <;> simp [ha]; omega

lemma pad_card (regular : Bool) (p : ℕ) (hp : regular = true → Even p) :
    Fintype.card (City (padded (I := I) regular p hp)) = rowSize regular * Fintype.card I + p := by
  simp [City,Bundle.Town,Bundle.Inner,Strip.Node,padded,Fintype.card_sigma,sum_add_distrib,
    Tie,Core]
  cases regular <;> simp [rowSize] <;> ring

omit [Fintype I] in
lemma pad_regular (regular : Bool) (p : ℕ) (hp : regular = true → Even p)
    (hr : regular = true) (a : Tie I) : (padded regular p hp a).chords ≠ 0 := by
  subst regular
  simp [padded]

theorem graphic (regular : Bool) :
    ∀ᶠ N : ℕ in atTop, (regular = true → Even N) → Graphic N regular (improvement regular) rate := by
  let k := rowSize regular
  have hk : k = 24 ∨ k = 36 := by cases regular <;> decide
  have hp : 0 < k*full := Nat.mul_pos (by omega) full_pos
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 scales
  filter_upwards [eventually_ge_atTop (max n₀ 36000000*(k*full))] with N hN hpar
  let n := N / (k*full)
  let p := N % (k*full)
  have hn : max n₀ 36000000 ≤ n := (Nat.le_div_iff_mul_le hp).mpr hN
  have hlarge := (max_le_iff.mp hn).2
  have : NeZero n := ⟨by omega⟩
  have he : k*(full*n)+p = N := by rw [← mul_assoc]; exact Nat.div_add_mod _ _
  have hx : p < k*full := Nat.mod_lt _ hp
  have hev : regular = true → Even p := by
    intro hr
    have := Nat.even_iff.mp (hpar hr)
    have h36 : k = 36 := by simp [k,rowSize,hr]
    rw [h36] at he
    rw [Nat.even_iff]
    omega
  obtain ⟨d,K,a,⟨A⟩⟩ := h₀ n (max_le_iff.mp hn).1
  let s := padded (I := Place steps n) regular p hev
  have hcard : Fintype.card (City s) = N := by
    rw [show s = padded regular p hev from rfl,pad_card,places_card]
    exact he
  have hnm : n ≤ N ∧ N ≤ 37 * Fintype.card (Place steps n) ∧
      1000000 * N ≤ (1000000*k+1)*Fintype.card (Place steps n) := by
    rw [places_card]
    rcases hk with h|h <;> rw [h] at he hx ⊢ <;> unfold full steps tails at he hx ⊢ <;> omega
  apply A.instance_of_layout a s regular (improvement regular)
    (pad_regular regular p hev) hcard hnm.1 hnm.2.1
  have hrr : (1000000:ℝ) * N ≤ (1000000 * (k:ℝ)+1) * Fintype.card (Place steps n) := by
    exact_mod_cast hnm.2.2
  cases regular
  · left
    norm_num [k,rowSize,improvement] at hrr ⊢
    linarith
  · right
    norm_num [k,rowSize,improvement] at hrr ⊢
    linarith

/-- One fixed host and selected tours simultaneously for all discounts.
In particular at full distances the approximation factor is 1.015855. -/
theorem subcubic :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Graphic N false 0.015855 c := by
  obtain ⟨N₀,h⟩ := eventually_atTop.1 (graphic false)
  exact ⟨rate,rate_pos,N₀,fun N hN => h N hN (by simp)⟩

/-- Every sufficiently large even size. At full distances the
approximation factor is 1.010570. -/
theorem cubic :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → Graphic N true 0.010570 c := by
  obtain ⟨N₀,h⟩ := eventually_atTop.1 (graphic true)
  exact ⟨rate,rate_pos,N₀,fun N hN he => h N hN (fun _ => he)⟩

end Hamilton
