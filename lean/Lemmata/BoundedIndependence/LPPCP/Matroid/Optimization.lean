module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Power

/-! Concrete approximation factors and unnormalized LP certificate slacks,
including maximum weight on all independent sets. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP.Bases.RS

lemma rescale {A B C : Type} {S : A → B → ℝ} {T : A → C → ℝ} {L c : ℝ}
    (h : Requires S L) (f : B → C) (hc : 0 < c) (he : ∀ i j, T i (f j) = c*S i j) :
    Requires T L := by
  intro I V _ _ _ P
  apply h I V
  exact { height := P.height, ineq := P.ineq, obj := fun i => c⁻¹ • P.obj i,
          point := P.point ∘ f, normalized := fun _ => P.normalized _,
          feasible := fun _ _ => P.feasible _ _,
          realize := fun i j => by simp [P.realize,he,inv_mul_cancel_left₀ hc.ne'],
          valid := fun i z hz hi => by
            rw [LinearMap.smul_apply,smul_eq_mul]
            exact mul_nonneg (by positivity) (P.valid i z hz hi) }

abbrev BasisAt (n : ℕ) := Base (family n).M
abbrev SetAt (n : ℕ) := {I : Finset (Ground (M n)) // (family n).M.Indep (I : Set (Ground (M n)))}
abbrev RowAt (n : ℕ) := Msg (GF n) (K n)

def forget (n : ℕ) (B : BasisAt n) : SetAt n := ⟨B.val,B.property.indep⟩

def expense (n : ℕ) (x : RowAt n) (B : BasisAt n) := (B.val \ price n x).card

def reward (n : ℕ) (x : RowAt n) (I : SetAt n) := (I.val ∩ price n x).card

lemma complement (n : ℕ) (x : RowAt n) (B : BasisAt n) :
    reward n x (forget n B) + expense n x B = M n :=
  (Finset.card_inter_add_card_sdiff B.val (price n x)).trans ((family n).full B)

/-- The same basis witnesses all three optima. -/
theorem optima (n : ℕ) (x : RowAt n) :
    (∀ B, D n ≤ expense n x B) ∧ (∀ I, reward n x I ≤ M n - D n) ∧
    ∃ B, expense n x B = D n ∧ reward n x (forget n B) = M n - D n := by
  refine ⟨(family n).lower x,fun I => (((family n).rule _).mp I.property).2 x,?_⟩
  obtain ⟨B,hB⟩ := (family n).attain x
  change expense n x B = D n at hB
  exact ⟨B,hB,by have := complement n x B; omega⟩

variable {α r s b : ℝ}

/-- Element costs `b` and `b+s`, exactly realized on all bases. -/
def minSlack (n : ℕ) (α b s : ℝ) (x : RowAt n) (B : BasisAt n) :=
  b*M n + s*expense n x B - (b*M n + s*D n)/α

/-- Zero/one costs are `b=0, s=1`. For strictly positive integer prices take
`b=1` and any integer `s > 16*(α-1)`. -/
theorem minimum (ha : 1 ≤ α) (hb : 0 ≤ b) (hs : 0 < s) (h : (α-1)*b < s/16) (hr : r < 1/6) :
    ∀ᶠ n : ℕ in atTop, Requires (minSlack n α b s) (exp ((M n:ℝ)^r/8192)) := by
  have ha' : 0 < α := by linarith
  let η := (s/16-(α-1)*b)/(s*α)
  have he : 0 < η := div_pos (by linarith) (by positivity)
  have he' : η ≤ 1/16 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  filter_upwards [fixed he he' hr] with n hn
  have hm : 0 < (M n:ℝ) := by exact_mod_cast size_pos n
  apply rescale hn id (mul_pos hs hm)
  intro x B
  have hd := (div_eq_iff hm.ne').mp (frac n)
  change b*M n + s*expense n x B - (b*M n + s*D n)/α = s*M n*((expense n x B : ℝ)/M n - η)
  rw [hd]; unfold η; field_simp; ring

theorem minimum_binary (ha : 1 ≤ α) (hr : r < 1/6) :
    ∀ᶠ n : ℕ in atTop, Requires (minSlack n α 0 1) (exp ((M n:ℝ)^r/8192)) :=
  minimum ha le_rfl one_pos (by norm_num) hr

theorem minimum_positive (ha : 1 ≤ α) (hr : r < 1/6) :
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ n : ℕ in atTop,
      Requires (minSlack n α 1 s) (exp ((M n:ℝ)^r/8192)) := by
  obtain ⟨s,hs⟩ := exists_nat_gt (16*(α-1))
  have hp : (0:ℝ) < s := by linarith
  exact ⟨s,by exact_mod_cast hp,minimum ha zero_le_one hp (by linarith) hr⟩

def maxSlack (n : ℕ) (α : ℝ) (x : RowAt n) (I : SetAt n) :=
  α*((M n:ℝ)-D n) - reward n x I

/-- Both maximum-weight bases and maximum-weight independent sets, on the
same fixed family. All weights are zero or one. -/
theorem maximum (ha : 1 ≤ α) (ha' : α < 16/15) (hr : r < 1/6) :
    ∀ᶠ n : ℕ in atTop,
      Requires (fun x B => maxSlack n α x (forget n B)) (exp ((M n:ℝ)^r/8192)) ∧
      Requires (maxSlack n α) (exp ((M n:ℝ)^r/8192)) := by
  let η := 1-α*(1-1/16)
  have he : 0 < η := by unfold η; linarith
  have he' : η ≤ 1/16 := by unfold η; linarith
  filter_upwards [fixed he he' hr] with n hn
  have hm : 0 < (M n:ℝ) := by exact_mod_cast size_pos n
  have eq (x : RowAt n) (B : BasisAt n) : maxSlack n α x (forget n B) =
      M n * gap (family n).M (price n) (M n) η x B := by
    have hb : (reward n x (forget n B):ℝ) + expense n x B = M n := by exact_mod_cast complement n x B
    change α*((M n:ℝ)-D n) - reward n x (forget n B) = (M n:ℝ)*((expense n x B:ℝ)/M n-η)
    rw [(div_eq_iff hm.ne').mp (frac n),eq_sub_of_add_eq hb]; unfold η; field_simp; ring
  exact ⟨rescale hn id hm eq,rescale hn (forget n) hm eq⟩

end LPPCP.Bases.RS
