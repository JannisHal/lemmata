module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Leader
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Weighted descriptions. Each flag removes three possible positions for
change marks. An initial bit per path is charged without any discount.
-/

namespace Cubic
variable {J E X : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
  (G : Cubic J E X) (O : Order E)

abbrev Code (J E : Type) := Σ _ : Finset J, Finset E × Finset E

def codes : Finset (Code J E) :=
  G.independentSets.sigma (fun S =>
    O.heads.powerset ×ˢ ((G.touched S)ᶜ).powerset)

def describe (w : Cube J → Cube E) (b : Cube J) : Code J E :=
  ⟨G.flags b (w b), O.initial (w b), O.marks (w b)⟩

def cost (z : ℝ) (c : Code J E) := z^(c.1.card + c.2.2.card)

omit [DecidableEq J] in
lemma describe_inj (w : Cube J → Cube E) : Function.Injective (G.describe O w) := by
  intro b c h
  have he := congrArg (fun u : Code J E => u.2) h
  have hw : w b = w c := O.decode (Prod.mk.inj he).1 (Prod.mk.inj he).2
  have hf : G.flags b (w b) = G.flags c (w c) := congrArg Sigma.fst h
  rw [hw] at hf
  exact G.same_target hf

lemma legal (w : Cube J → Cube E) (hw : ∀ b, G.Leader O b (w b)) :
    univ.image (G.describe O w) ⊆ G.codes O := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := mem_image.mp ha
  exact mem_sigma.mpr ⟨G.independent_iff.mpr (hw b).2.1,mem_product.mpr
    ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (hw b).2.2⟩⟩

lemma lower_count (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) (r : ℕ)
    (h : ∀ b, ∃ v, G.score O b v ≤ r) :
    2^Fintype.card J * z^r ≤ ∑ c ∈ G.codes O, cost z c := by
  choose w hw using G.leader O
  have hs := G.legal O w hw
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := cost z)
    (fun c _ _ => by unfold cost; positivity))
  rw [sum_image (G.describe_inj O w).injOn]
  have he : 2^Fintype.card J * z^r = ∑ _ : Cube J, z^r := by
    simp [Cube]
  rw [he]
  refine sum_le_sum ?_
  intro b _
  obtain ⟨v,hv⟩ := h b
  exact pow_le_pow_of_le_one hz.le hz' (((hw b).1 v).trans hv)

omit [DecidableEq J] in
lemma code_sum (z : ℝ) (hz : 0 < z) :
    (∑ c ∈ G.codes O, cost z c) = 2^O.heads.card * (1+z)^Fintype.card E *
      ∑ S ∈ G.independentSets, (z/(1+z)^3)^S.card := by
  rw [codes,sum_sigma,mul_sum]
  refine sum_congr rfl ?_
  intro S hS
  have hc := G.touched_card (G.independent_iff.mp hS)
  have he : (1+z)^Fintype.card E =
      (1+z)^((G.touched S)ᶜ).card * ((1+z)^3)^S.card := by
    rw [← pow_mul,← hc,← pow_add,card_compl_add_card]
  rw [sum_product,he]
  simp only [cost,pow_add,← mul_sum,subset_weight,sum_const,card_powerset,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,div_pow]
  field_simp

end Cubic

namespace Cubic
variable {J E X : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] (G : Cubic J E X) (O : Order E)

lemma entropy (r : ℕ) (h : ∀ b, ∃ v, G.score O b v ≤ r)
    (hr : r ≤ Fintype.card E) :
    (2^(Fintype.card J + 3*(Fintype.card E - r)) : ℝ)^3 ≤
      (2^O.heads.card)^3 * (609934025:ℝ)^Fintype.card X := by
  let z : ℝ := 1/8
  let a := z / (1+z)^3
  let I := ∑ S ∈ G.independentSets, a^S.card
  have hz : 0 < z := by norm_num [z]
  have ha : 0 < a := by unfold a; positivity
  have hh := G.lower_count O z hz (by norm_num [z]) r h
  rw [G.code_sum O z hz] at hh
  have hL : (2^(Fintype.card J + 3*(Fintype.card E-r)) : ℝ) =
      2^Fintype.card J * z^r * 8^Fintype.card E := by
    have he : (8:ℝ)^Fintype.card E = 8^r * 8^(Fintype.card E-r) := by
      rw [← pow_add,Nat.add_sub_of_le hr]
    rw [he,pow_add,pow_mul,show (2:ℝ)^3 = 8 by norm_num]
    unfold z
    rw [div_pow,one_pow]
    field_simp
  have hU : 2^O.heads.card * (1+z)^Fintype.card E * I * 8^Fintype.card E =
      2^O.heads.card * 9^Fintype.card E * I := by
    rw [mul_right_comm _ I, mul_assoc (2^O.heads.card),← mul_pow,
      show (1+z)*8 = 9 by norm_num [z]]
  have hx : (Fintype.card E) = 3 * Fintype.card X := by
    have hv : ∑ x, (G.row (G.split (false,x))).card = Fintype.card E := by
      have ht (x : X) : G.row (G.split (false,x)) =
          univ.filter (fun i => G.left i = x) := by
        ext i
        simp [G.mem_lo,eq_comm]
      simp only [ht]
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (by simp),card_univ]
    simpa [G.triple,mul_comm] using hv.symm
  have hi := G.independent_sum a ha
  have ht := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (8:ℝ)^Fintype.card E)
  rw [← hL,hU] at ht
  refine (pow_le_pow_left₀ (by positivity) ht 3).trans ?_
  rw [mul_pow,mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans (le_of_eq ?_)
  rw [hx,←pow_mul,show 3*Fintype.card X*3 = 9*Fintype.card X by omega,
      pow_mul,←mul_pow]
  congr 1
  norm_num [a,z]

end Cubic

end FixedHost.Rank.Paired
