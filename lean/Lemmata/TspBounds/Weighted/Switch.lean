module

public import Lemmata.TspBounds.Weighted.Board
public import Lemmata.TspBounds.Weighted.Check

@[expose] public section

namespace Lemmata.TspBounds

/-! Switch prices and the contraction with two lower port vectors.
A zero earns the larger charge only at a hub. -/
noncomputable section
namespace TspWeighted
open Finset TspCount

abbrev Reading := Bool × Bool × Bool × Bool
def valid (p : Reading) := (p.1 ^^ p.2.1) = (p.2.2.1 ^^ p.2.2.2)
instance (p) : Decidable (valid p) := by unfold valid; infer_instance

def toll (hub t : Bool) (p : Reading) : ℕ :=
  if p.1 ^^ p.2.1 then (if t ^^ p.1 ^^ p.2.2.1 then 14 else 0)
  else if hub && !p.1 && !p.2.2.1 then 43 else 15

def z : ℝ := 21/26
def A : ℝ := 1+z^14
def D : ℝ := 2*z^15
def B (hub : Bool) : ℝ := if hub then 2*z^43 else D
def CH : ℝ := 111183/100000
def CL : ℝ := 113152/100000
def P : ℝ := CH*CL^2

lemma z_pos : 0 < z := by norm_num [z]
lemma z_lt : z < 1 := by norm_num [z]
lemma CH_pos : 0 < CH := by norm_num [CH]
lemma CL_pos : 0 < CL := by norm_num [CL]
lemma P_pos : 0 < P := by unfold P; have := CH_pos; have := CL_pos; positivity

def term (hub t : Bool) (p : Reading) : ℝ := if valid p then z^toll hub t p else 0
def mass (hub : Bool) (p : Reading) : ℝ := ∑ t, term hub t p

lemma term_nn (hub t : Bool) (p) : 0 ≤ term hub t p := by
  unfold term
  split
  · exact pow_nonneg z_pos.le _
  · exact le_rfl

lemma mass_nn (hub : Bool) (p) : 0 ≤ mass hub p :=
  sum_nonneg fun _ _ => term_nn _ _ _

lemma mass_pos {hub : Bool} {p : Reading} (h : valid p) : 0 < mass hub p := by
  have ht (t) : 0 < term hub t p := by rw [term,ite_eq_left h]; exact pow_pos z_pos _
  exact sum_pos (fun _ _ => ht _) univ_nonempty

abbrev Vec := Bool → ℝ
abbrev Mat := Bool → Bool → ℝ

def sq (X : Vec) := X false ^ 2 + X true ^ 2
def frob (M : Mat) := (M false false)^2 + (M false true)^2 + (M true false)^2 + (M true true)^2
def applyM (M : Mat) (X : Vec) : Vec := fun i => ∑ j, M i j * X j

lemma sq_nn (X : Vec) : 0 ≤ sq X := add_nonneg (sq_nonneg _) (sq_nonneg _)
lemma contract (M : Mat) (X : Vec) : sq (applyM M X) ≤ frob M * sq X := by
  simpa only [sq,frob,applyM,Fintype.sum_bool,add_comm (M false true * _),
    add_comm (M true true * _)] using TspSwitch.contract
      (M false false) (M false true) (M true false) (M true true) (X false) (X true)

def matrix (hub : Bool) (X Y : Vec) : Mat :=
  fun i j => ∑ a, ∑ b, mass hub (i,a,j,b) * X a * Y b

lemma matrix_formula (h : Bool) (X Y : Vec) :
    matrix h X Y false false = A*X true*Y true+B h*X false*Y false ∧
    matrix h X Y false true = A*X true*Y false+D*X false*Y true ∧
    matrix h X Y true false = A*X false*Y true+D*X true*Y false ∧
    matrix h X Y true true = A*X false*Y false+D*X true*Y true := by
  simp [matrix,mass,term,toll,valid,A,B,D]
  exact ⟨.inl (.inl (add_comm _ _)),by ring,by ring⟩

lemma matrix_pos (h : Bool) {X Y : Vec} (hx : ∀ a, 0 < X a) (hy : ∀ b, 0 < Y b)
    (i j) : 0 < matrix h X Y i j := by
  have hz : valid (i,!i,j,!j) := by cases i <;> cases j <;> rfl
  have nn (a b) : 0 ≤ mass h (i,a,j,b) * X a * Y b :=
    mul_nonneg (mul_nonneg (mass_nn _ _) (hx a).le) (hy b).le
  exact sum_pos' (fun a _ => sum_nonneg fun b _ => nn a b)
    ⟨!i,mem_univ _,sum_pos' (fun b _ => nn _ _)
      ⟨!j,mem_univ _,mul_pos (mul_pos (mass_pos hz) (hx _)) (hy _)⟩⟩

lemma scalar (h : Bool) (x y : ℝ) :
    TspSwitch.fourSquares A (B h) D x y ≤ (if h then CH else CL)^2 * (1+x^2) * (1+y^2) := by
  cases h
  · have ha : 0 < A := by have := z_pos; unfold A; positivity
    have hd : 0 < D := by have := z_pos; unfold D; positivity
    have he : A + D ≤ CL := by norm_num [A,D,CL,z]
    exact (TspSwitch.leaf_factor A D x y ha hd).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg ha.le hd.le) he 2) (by positivity)) (by positivity))
  · exact TspSwitch.metric_factor x y

set_option maxHeartbeats 800000 in
lemma matrix_bound (h : Bool) {X Y : Vec} (hx : ∀ a, 0 < X a) (hy : ∀ b, 0 < Y b) :
    frob (matrix h X Y) ≤ (if h then CH else CL)^2 * sq X * sq Y := by
  have h₁ := hx false
  have h₂ := hy false
  obtain ⟨e,f,g,k⟩ := matrix_formula h X Y
  rw [frob,e,f,g,k,sq,sq]
  have hs := scalar h (X true / X false) (Y true / Y false)
  unfold TspSwitch.fourSquares at hs
  field_simp at hs
  convert hs using 1; ring

end TspWeighted
