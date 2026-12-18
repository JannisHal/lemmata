module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Conflict

/-! From the actual amplified family to binary vertex weights on a fixed graph.
Padding and repeated queries require no regularity or distinctness assumptions. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter
namespace LPPCP
variable {X Y : Type} {m M K d t n L p R : ℕ} {u : X → Cube m} {v : Y → Cube m}
  {η ρ c s H : ℝ}

/-- Lower the target certificate as well as the source certificate, with no
change to soundness, scope, common encoding, or correction. -/
def Reduction.retarget (Q : Reduction u v η M K d t c s) (a : ℝ) :
    Reduction u v (a*η) M K d t (a*c) s :=
  { Q with
    calibrated := by rw [mul_left_comm,Q.calibrated]
    identity := by
      intro x y
      have ha := Q.calibrated
      have hw : 0 < mix 1 d := by unfold mix; positivity
      have hid := Q.identity x y
      unfold slack output at hid ⊢
      rw [mul_sub Q.α, mul_sub ((K+1:ℝ) / mix 1 d),ha] at hid
      rw [mul_sub Q.α, mul_left_comm Q.α a η,ha,mul_sub ((K+1:ℝ) / mix 1 d)]
      have he (r : ℝ) : ((K+1:ℝ) / mix 1 d)*(mix 1 d*r/(K+1:ℝ)) = r := by field_simp
      rw [he] at hid ⊢; linarith }

namespace Conflict
open Quadratic

def address (v : V) : LHS V → Fin 3 → V
  | .zero => fun _ => v
  | .unary i => fun _ => i
  | .quadratic w i j => ![w,i,j]

def read : LHS V → Cube 3 → Bool
  | .zero => fun _ => false
  | .unary _ => fun z => z 0
  | .quadratic .. => fun z => z 0 ^^ (z 1 && z 2)

lemma read_eq (v : V) (l : LHS V) (y : V → Bool) : read l (y ∘ address v l) = l.value y := by
  cases l <;> rfl

def compiled (d : ℕ) (C : Tests M p K R) (b : X → Cube M) (hM : 0 < M) :
    Host X (Checks M K R 1 d) (Var M p K R) where
  addr j := address (.inl ⟨0,hM⟩) (lhs C j)
  fail x j z := target (b x) j ^^ read (lhs C j) z

lemma compiled_eq (d : ℕ) (C : Tests M p K R) (b : X → Cube M) (hM : 0 < M)
    (x : X) (w : Assignment M p K R) :
    (compiled d C b hM).bad x (assignment w) = violation 1 d C (b x) w := by
  simp only [Host.bad,Host.view,compiled,violation,failure_eq,read_eq]

variable (A : Amplified n m L M K d t ρ c s H) (hM : 0 < M)

abbrev targetHost := compiled d A.Q.C (eval A.Q.B ∘ rhs A.A A.b) hM

lemma hard : (targetHost A hM).Hard (mix 1 d*c/(K+1:ℝ)) H := by
  have hR := A.Q.tapes
  have : Nonempty (Checks M K A.Q.R 1 d) := Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  apply Host.transfer
  have h : Requires (output 1 d A.Q.C (eval A.Q.B ∘ rhs A.A A.b) c) H := fun _ _ _ _ _ => A.hard
  refine Bases.RS.rescale h assignment (by norm_num : (0:ℝ) < 1) ?_
  intro x w; rw [one_mul]; unfold targetHost output; rw [compiled_eq]

lemma cost (x : Cube n) (y : Var M A.Q.p K A.Q.R → Bool) :
    mix 1 d*s/(K+1:ℝ) ≤ (targetHost A hM).bad x y := by
  obtain ⟨w,rfl⟩ := assignment.surjective y
  unfold targetHost; rw [compiled_eq]; exact A.Q.sound x w

structure Result (X J V : Type) [Fintype J] (D : Host X J V) (u v H : ℝ) : Prop where
  hard : D.Hard u H
  max : ∀ x (I : D.Stable), (1+(v-u)/8)*D.profit x I.val ≤ (Fintype.card J:ℝ)*(1-u)
  clique : ∀ x (I : D.Clique), (1+(v-u)/8)*D.profit x I.val ≤ (Fintype.card J:ℝ)*(1-u)
  min : ∀ x (I : D.Cover), (1+(v-u)/8)*((∑ a, D.price x a) - (Fintype.card J:ℝ)*(1-u)) ≤ D.profit x I.val

theorem application (hc : 0 < mix 1 d*c/(K+1:ℝ)) (hcs : mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ))
    (hs : mix 1 d*s/(K+1:ℝ) < 1) :
    Result _ _ _ (targetHost A hM) (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H := by
  have hR := A.Q.tapes
  have : Nonempty (Checks M K A.Q.R 1 d) := Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  have h := (targetHost A hM).sound (cost A hM) hc.le hcs.le hs.le
  exact ⟨hard A hM,fun x => (h x).1,fun x => (h x).2.1,fun x => (h x).2.2⟩

/-- No hardness, PCP, or graph hypothesis. The ground size is exactly eight
vertices per check; the number of tapes is bounded by `A.Q.size`. -/
theorem from_pcp (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c s κ : ℝ), 1 ≤ L ∧ 0 < κ ∧
      0 < mix 1 d*c/(K+1:ℝ) ∧ mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ) ∧
      mix 1 d*s/(K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      let H := Real.exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ))
      ∃ (A : Amplified (3*n) (n*L) L (sampleSize (n*L) γ) K d t ρ c s H)
        (hM : 0 < sampleSize (n*L) γ),
        Result _ _ _ (targetHost A hM) (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H := by
  intro γ
  obtain ⟨L,K,d,t,c,s,κ,hL,hκ,hc,hcs,hs,h⟩ := amplified_unconditional hρ hr
  refine ⟨L,K,d,t,c,s,κ,hL,hκ,hc,hcs,hs,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn h₁
  obtain ⟨A⟩ := hn
  have hM := sampleSize_pos (show 0 < n*L by positivity) (show 0 < γ by unfold γ; linarith)
  exact ⟨A,hM,application A hM hc hcs hs⟩

end Conflict
end LPPCP
