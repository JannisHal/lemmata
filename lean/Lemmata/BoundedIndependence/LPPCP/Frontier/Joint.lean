module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Cover

/-! Simultaneous readout without assuming codes or padded circuits.
The already proved code at rate 24/256 suffices at distance 1/128. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
variable {p b M : ℕ}

def length (b : ℕ) := 256*(b+1)
def tapes (b t : ℕ) := (Cover.room b (24*(b+1)) (length b))^t + 1

/-- The same word, with separate proof blocks, pays for every feature
simultaneously. All size bounds depend on the input budget, not the rows. -/
theorem joint : ∃ (t : ℕ) (τ : ℝ), 0 < τ ∧ ∀ {p b} (C : Cover p), C.Small b →
    (∃ v, C.accepts v) → ∃ (D : Cube p → Cube (length b)) (L : Lists (length b) p),
      (∀ j, L.P j + L.R j ≤ tapes b t) ∧ L.Joint C.accepts D τ := by
  obtain ⟨t,B,hB,h⟩ := Near.presentation_pcpp
  refine ⟨t,1/(512*B),by positivity,?_⟩
  intro p b C hc hn
  let k := 24*(b+1)
  let M := length b
  have hm : 0 < M := by unfold M length; omega
  obtain ⟨A,_,ha⟩ := Bases.good_code (b+1) (by omega)
  let D : Cube p → Cube M := fun v => eval A (Cover.fill k v)
  have hd (x y : Cube p) (hxy : x ≠ y) : (M:ℝ)/128 ≤ dist (D x) (D y) := by
    have hi : p ≤ k := by unfold k; have := hc.1; omega
    have hu := ha (Cover.fill k x) (Cover.fill k y) (fun e => hxy (Cover.inject hi e))
    apply le_trans _ hu; unfold M length; push_cast; linarith
  let W (j : Fin p) (z : Cube (M+M)) := ∃ v, C.accepts v ∧ padded (D v) (v j) = z
  have hw (j) : ∃ z, W j z := by obtain ⟨v,hv⟩ := hn; exact ⟨_,v,hv,rfl⟩
  choose P R T hr hs he ht using fun j => h (by omega : 0 < M+M) (W j) _ (hw j) (C.language A hm j)
  let L : Lists M p := ⟨P,R,T,hr⟩
  refine ⟨D,L,fun j => (hs j).trans ((Nat.pow_le_pow_left (C.size A hm j hc) _).trans
    (Nat.le_succ _)),?_,?_⟩
  · intro v hv
    choose π hπ using fun j => he j _ ⟨v,hv,rfl⟩
    exact ⟨π,fun j => by simp [L,Lists.err,localRejection,hπ,val]⟩
  · intro z u π
    have find : ∃ v, C.accepts v ∧ ∀ y, C.accepts y → v ≠ y → (M:ℝ)/256 ≤ dist z (D y) := by
      by_cases good : ∃ v, C.accepts v ∧ dist z (D v) < (M:ℝ)/256
      · obtain ⟨v,hv,hv'⟩ := good
        refine ⟨v,hv,fun y _ hne => ?_⟩
        have hg := dist_triangle (D v) z (D y); rw [dist_symm (D v) z] at hg
        linarith [hd v y hne]
      · push Not at good; obtain ⟨v,hv⟩ := hn; exact ⟨v,hv,fun y hy _ => good y hy⟩
    obtain ⟨v,hv,hfind⟩ := find
    refine ⟨v,hv,fun j => ?_⟩
    by_cases hj : u j = v j
    · rw [hj,Bool.xor_self,show val false = 0 from rfl,mul_zero]
      exact div_nonneg (sum_nonneg fun _ _ => val_nn _) (by positivity)
    have hb : val (u j ^^ v j) = 1 := by revert hj; cases u j <;> cases v j <;> simp [val]
    obtain ⟨_,⟨y,hy,rfl⟩,hh⟩ := ht j (padded z (u j)) (π j)
    have lower : (1:ℝ)/512 ≤ dist (padded z (u j)) (padded (D y) (y j)) / (M+M:ℕ) := by
      rw [padded_dist,le_div_iff₀ (by positivity)]; push_cast
      by_cases hxy : v = y
      · subst y; rw [hb]
        have hnn : 0 ≤ dist z (D v) := sum_nonneg fun _ _ => val_nn _
        linarith
      · linarith [hfind y hy hxy,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (val_nn (u j ^^ y j))]
    rw [hb,mul_one,div_le_iff₀ (by positivity)]
    change 1 ≤ localRejection (T j) (padded z (u j)) (π j) * _
    linarith only [lower.trans hh]
end LPPCP.Frontier
