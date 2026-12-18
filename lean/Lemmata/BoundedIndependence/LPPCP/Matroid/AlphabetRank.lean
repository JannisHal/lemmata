module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Alphabet
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Optimization

/-! From bit serialization to the actual maximum-weight LP slack over a
large alphabet. Only the column symbol is needed to factor each correction. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP.Bases.RS.Large
variable {F : Type} [DecidableEq F] {m k h d : ℕ} {α η s : ℝ}

def diffCost (b : F ≃ Cube h) (a c : F) := dist (b a) (b c) - if a ≠ c then 1 else 0

lemma diff_nn (b : F ≃ Cube h) (a c : F) : 0 ≤ diffCost b a c := by
  by_cases he : a = c
  · simp [he,diffCost,dist_self]
  rw [diffCost,ite_eq_left he,sub_nonneg,← count_eq]
  have hn : 0 < count (b a) (b c) := by
    apply card_pos.mpr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (b.injective.ne he)
    exact ⟨i,by simp [support,xor,hi]⟩
  exact_mod_cast hn

lemma sum_diff (b : F ≃ Cube h) (x y : Fin m → F) :
    ∑ i, diffCost b (x i) (y i) = dist (join b x) (join b y) - (errors x y).card := by
  simp only [diffCost,sum_sub_distrib,sum_boole,join_dist,errors]

variable [Field F] [Fintype F] (v : Fin m ↪ F) (hm : m = k+2*d)

def certificate (α : ℝ) (x : Msg F k) (I : Free v hm) := α*((m:ℝ)-d) - payoff v hm x I

abbrev onBases (α : ℝ) (x : Msg F k) (B : Base (mat v hm)) := certificate v hm α x (forget v hm B)

/-- The two formulations use the same optimum; both include every monic
transversal among the columns. -/
theorem finite (hb : Fintype.card F = 2^h) (hh : 0 < h) (hp : 0 < m)
    (he : (m:ℝ)*η = m - α*((m:ℝ)-d)) (hη : 0 < η) (hη' : η ≤ 1)
    (hs : 512 ≤ s) (hs' : s^6 ≤ k*(η/h)^9) :
    let L := η/h/8 * exp (s/4096) - (m * Fintype.card F : ℕ) - 1
    Requires (onBases v hm α) L ∧ Requires (certificate v hm α) L := by
  classical
  intro L
  let b : F ≃ Cube h := Fintype.equivOfCardEq (by simp [hb])
  have h₁ : UniformTo (Law.uniform (Msg F k)) (fun x => join b (code v x)) k := by
    simpa only [zero_add,code] using uniform (k := k) v b 0
  have h₂ : UniformTo (Law.uniform (Msg F k)) (fun x => join b (monicWord v x)) k :=
    uniform (k := k) v b (Polynomial.X^k)
  have hηh : η / h ≤ 1 := (div_le_one (by positivity)).mpr (hη'.trans (by exact_mod_cast hh))
  have hr := Wide.separated_six h₁ h₂ (by positivity) (by positivity : 0 < η / h) hηh hs hs'
  let C := fun (x y : Msg F k) => ∑ i, diffCost b (code v x i) (monicWord v y i)
  have hc : RankLE C (m * Fintype.card F) := by
    have hl := RankLE.sum univ (fun i (x y : Msg F k) => diffCost b (code v x i) (monicWord v y i))
      (fun _ => Fintype.card F) (fun i _ => rowRank (fun x z => diffCost b (code v x i) z)
        (fun _ _ => diff_nn b _ _) (fun y => monicWord v y i))
    simpa [C] using hl
  have hR : RankLB (onBases v hm α) (η/h/8 * exp (s/4096) - (m * Fintype.card F : ℕ)) := by
    apply LPPCP.transfer (basis v hm) (a := ((m*h : ℕ):ℝ)) (by positivity) (b := 1) zero_le_one _ hc hr
    intro x y
    have hw : (payoff v hm x (forget v hm (basis v hm y)) : ℝ) + (errors (code v x) (monicWord v y)).card = m := by
      change ((pairs (monicWord v y) ∩ pairs (code v x)).card:ℝ) + _ = _
      rw [inter_comm]; exact_mod_cast common (code v x) (monicWord v y)
    unfold C onBases certificate
    rw [sum_diff,slack,mul_sub,mul_div_cancel₀ _ (by positivity),Nat.cast_mul,mul_assoc,
      mul_div_cancel₀ _ (by positivity)]
    linarith only [hw,he]
  let _ : Nonempty (Base (mat v hm)) := ⟨basis v hm 0⟩
  have hB : Requires (onBases v hm α) L := hR.requires (by unfold L; linarith)
  exact ⟨hB,rescale hB (forget v hm) one_pos (by intros; rw [one_mul])⟩

end LPPCP.Bases.RS.Large
