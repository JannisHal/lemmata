module

public import Lemmata.PerfectComm.Paper.Requests

@[expose] public section

/-! Independent retries at a fixed public state. Each probability below
is computed on a finite prefix of the actual independent vertex draws.
The first-success probabilities sum to one and their mean is at most two. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Sample
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored
variable {α : Type} {V X : Finset α} {E : SimpleGraph α} {w : α → ℝ}
  {m M D : ℕ} {η p : ℝ} {P Q : List α → Prop}

lemma complement (P : List α → Prop) (n : ℕ) :
    chance w V n (fun l => ¬P l) + chance w V n P = Weighted.mass w V ^ n := by
  induction n generalizing P with
  | zero => by_cases h : P [] <;> simp [chance,h]
  | succ n ih =>
    rw [chance,chance,← sum_add_distrib,pow_succ',Weighted.mass,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [← mul_add,ih (fun l => P (x::l))]
    rfl

lemma blocks (P Q : List α → Prop) (i j : ℕ) :
    chance w V (i+j) (fun l => P (l.take i) ∧ Q (l.drop i)) =
      chance w V i P * chance w V j Q := by
  induction i generalizing P with
  | zero =>
    by_cases h : P []
    · simp [chance,h]
    · have z (k) : chance w V k (fun _ => False) = 0 := by
        induction k with
        | zero => simp [chance]
        | succ k ih => simp [chance,ih]
      simp [chance,h,z]
  | succ i ih =>
    rw [Nat.succ_add,chance,chance,sum_mul]
    apply sum_congr rfl
    intro x _
    simp only [List.take_succ_cons,List.drop_succ_cons,mul_assoc]
    exact congrArg (w x * ·) (ih (fun l => P (x::l)))

def rejected (M : ℕ) (P : List α → Prop) : ℕ → List α → Prop
  | 0, _ => True
  | k+1, l => ¬P (l.take M) ∧ rejected M P k (l.drop M)

/-- Probability the first accepted sample occurs on attempt k+1. -/
def firstSuccess (w : α → ℝ) (V : Finset α) (M : ℕ) (P : List α → Prop) (k : ℕ) :=
  chance w V (k*M+M) (fun l => rejected M P k (l.take (k*M)) ∧ P (l.drop (k*M))) /
    Weighted.mass w V ^ (k*M+M)

lemma first_eq (k : ℕ) :
    firstSuccess w V M P k =
      (chance w V M (fun l => ¬P l) / Weighted.mass w V^M)^k *
      (chance w V M P / Weighted.mass w V^M) := by
  have fail (i : ℕ) : chance w V (i*M) (rejected M P i) =
      chance w V M (fun l => ¬P l)^i := by
    induction i with
    | zero => simp [chance,rejected]
    | succ i ih =>
      rw [Nat.succ_mul,add_comm,pow_succ',← ih]
      exact blocks (fun l => ¬P l) (rejected M P i) M (i*M)
  rw [firstSuccess,blocks,fail,pow_add,mul_comm k,pow_mul,div_pow,div_mul_div_comm]

theorem retry (nn : NN w) (pw : 0 < Weighted.mass w V)
    (ok : 1/2 * Weighted.mass w V ^ M ≤ chance w V M P) :
    HasSum (firstSuccess w V M P) 1 ∧
    ∃ t ≤ (2:ℝ), HasSum (fun k : ℕ => (k+1:ℝ)*firstSuccess w V M P k) t := by
  let r := chance w V M (fun l => ¬P l) / Weighted.mass w V ^ M
  have pos : 0 ≤ r := div_nonneg (chance_pos nn _ _ _) (by positivity)
  have f : chance w V M P / Weighted.mass w V ^ M = 1-r := by
    rw [eq_sub_iff_add_eq,← add_div,add_comm,complement,div_self (by positivity)]
  have le : r ≤ 1/2 := by
    have low := (le_div_iff₀ (by positivity : 0 < Weighted.mass w V ^ M)).mpr ok
    linarith
  have lt : r < 1 := by linarith
  have ne : 1-r ≠ 0 := by linarith
  have eq (k : ℕ) : firstSuccess w V M P k = r^k*(1-r) := by rw [first_eq,f]
  have geom := hasSum_geometric_of_lt_one pos lt
  have der := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖r‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg pos])
  constructor
  · rw [show firstSuccess w V M P = fun k => r^k*(1-r) from funext eq]
    simpa only [inv_mul_cancel₀ ne] using geom.mul_right (1-r)
  · refine ⟨(1-r)⁻¹,?_,?_⟩
    · rw [← one_div,div_le_iff₀ (by linarith : 0 < 1-r)]
      linarith
    have formula : (r/(1-r)^2+(1-r)⁻¹)*(1-r) = (1-r)⁻¹ := by field_simp; ring
    have s := (der.add geom).mul_right (1-r)
    rw [formula] at s
    convert s using 1
    ext k
    rw [eq]
    ring

open Lemmata.PerfectComm.Multi

/-- Only the distinct, unmarked vertices of the sample need to be colored. -/
def Colors (G E : SimpleGraph α) (X : Finset α) (d : α → ℕ)
    (pick : List α → Palette α m) :=
  ∀ l, ClearOn E X l.toFinset → (∀ i, G.IsIndepSet (pick l i : Set α)) ∧
    (∀ i, pick l i ⊆ X) ∧ ∀ x ∈ l.toFinset ∩ X, d x ≤ count (pick l) x

theorem colors_exist {G : SimpleGraph α} {d : α → ℕ}
    (pg : PerfectOn G X) (cap : RequestBound G E X d m) :
    ∃ pick : List α → Palette α m, Colors G E X d pick := by
  let pick (l : List α) := if h : ClearOn E X l.toFinset then
    (feasible_sample pg cap h).choose else fun _ : Fin m => ∅
  refine ⟨pick,fun l h => ?_⟩
  simp only [pick,dite_eq_left h]
  exact (feasible_sample pg cap h).choose_spec

/-- This test checks a single branch. No search over other branches is needed. -/
def accepted (G E : SimpleGraph α) (w : α → ℝ) (X : Finset α) (d : α → ℕ)
    (p : ℝ) (pick : List α → Palette α m) (l : List α) :=
  ClearOn E X l.toFinset ∧ Meets G w X d p (route G w X d p (pick l) (fun _ => X) l)

/-- Conditional on the public data, any multicoloring rule has mean at
most two attempts. Only a marked edge or failed output test causes a retry. -/
theorem expected_trials {G : SimpleGraph α} {d : α → ℕ} (nn : NN w)
    (pw : 0 < Weighted.mass w V) (xv : X ⊆ V) (pd : 1 ≤ D)
    (eq : Weighted.mass w V = D*p) (pe : 0 ≤ η) (marks : Sparse E w X η)
    (size : (trials m D : ℝ)^2*η ≤ Weighted.mass w V/4)
    (pick : List α → Palette α m) (ok : Colors G E X d pick) :
    (let a := firstSuccess w V (trials m D) (accepted G E w X d p pick)
     HasSum a 1 ∧ ∃ t ≤ (2:ℝ), HasSum (fun k : ℕ => (k+1:ℝ)*a k) t) := by
  apply retry nn pw
  apply (success_probability nn pw xv pd eq pe marks size G d).trans
  apply chance_mono nn
  rintro l ⟨clear,stop⟩
  obtain ⟨stable,sub,req⟩ := ok l clear
  exact ⟨clear,route_ok nn l (fun _ => le_rfl) stable sub req stop⟩

end Lemmata.PerfectComm.Paper.Sample
