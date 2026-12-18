module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Cover

/-! Simultaneous one-sided rounding for both the row-dependent and
fixed-host characterizations. A slot of type `j` has a fixed unary left
side. Its requested sign is the only bit that the objective can change. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
variable {p Q : ℕ} {X Y : Type}

structure Form (p : ℕ) where
  b : ℝ
  a : Fin p → ℝ
  A : Fin p → ℝ
  dominates : ∀ i, |a i| ≤ A i
  norm : |b| + ∑ i, A i ≤ 1

namespace Form
variable (f : Form p)

def value (v : Cube p) := affine f.b f.a v

def mult (Q : ℕ) (j : Fin p) := ⌈(Q:ℝ)*f.A j⌉₊
def pos (Q : ℕ) (j : Fin p) := ⌊(Q:ℝ)*f.a j + f.mult Q j⌋₊
def base (Q : ℕ) := ⌊(Q:ℝ)*(2+f.b)⌋₊ - p - ∑ j, f.mult Q j

def capacity (Q : ℕ) : Option (Fin p) → ℕ
  | none => 4*Q-∑ j, 2*f.mult Q j
  | some j => 2*f.mult Q j

def asks (Q : ℕ) : Option (Fin p) → ℕ
  | none => f.base Q
  | some j => f.pos Q j

def votes (Q : ℕ) (v : Cube p) (j : Fin p) :=
  if v j then 2*f.mult Q j - f.pos Q j else f.pos Q j

def gain (Q : ℕ) (v : Cube p) := f.base Q + ∑ j, f.votes Q v j

def excess (Q : ℕ) (j : Fin p) := (Q:ℝ)*f.a j + f.mult Q j - f.pos Q j

def reserve (Q : ℕ) := (Q:ℝ)*(2+f.b) - f.base Q - (∑ j, (f.mult Q j:ℝ))

lemma width (j : Fin p) : |(Q:ℝ)*f.a j| ≤ f.mult Q j := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (f.dominates _) (by positivity)).trans (Nat.le_ceil _)

lemma rounds (j : Fin p) : f.pos Q j ≤ 2*f.mult Q j ∧ 0 ≤ f.excess Q j ∧ f.excess Q j < 1 := by
  have hw := abs_le.mp (f.width (Q := Q) j)
  have he : 0 ≤ (Q:ℝ)*f.a j + f.mult Q j := by linarith
  have hl := Nat.floor_le he; have hr := Nat.lt_floor_add_one ((Q:ℝ)*f.a j + f.mult Q j)
  unfold excess pos
  refine ⟨?_,by linarith,by linarith⟩
  exact_mod_cast (show (⌊(Q:ℝ)*f.a j + f.mult Q j⌋₊:ℝ) ≤ 2*(f.mult Q j:ℝ) by linarith)

lemma mass : ((∑ j, f.mult Q j):ℝ) + (Q:ℝ)*|f.b| ≤ Q + p := by
  have he : (∑ j, (f.mult Q j : ℝ)) ≤ ∑ j, ((Q:ℝ)*f.A j+1) := by
    apply sum_le_sum; intro j _
    exact (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _)
      ((abs_nonneg _).trans (f.dominates j)))).le
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left f.norm (Nat.cast_nonneg (α := ℝ) Q)]

lemma accounting (hq : 2*p+1 ≤ Q) :
    (∑ i, f.capacity Q i) = 4*Q ∧ (∀ i, f.asks Q i ≤ f.capacity Q i) ∧
    (p:ℝ) ≤ f.reserve Q ∧ f.reserve Q ≤ (p:ℝ)+1 := by
  let n := ∑ j, f.mult Q j
  let m := ⌊(Q:ℝ)*(2+f.b)⌋₊
  have hm := f.mass (Q := Q)
  rw [← Nat.cast_sum] at hm
  change (n:ℝ) + _ ≤ _ at hm
  have ha := mul_le_mul_of_nonneg_left (le_abs_self f.b) (Nat.cast_nonneg (α := ℝ) Q)
  have hb := mul_le_mul_of_nonneg_left (neg_le_abs f.b) (Nat.cast_nonneg (α := ℝ) Q)
  have hp : 2*(p:ℝ)+1 ≤ Q := by exact_mod_cast hq
  have hn : (0:ℝ) ≤ n := by positivity
  have h₀ : (n:ℝ)+p ≤ (Q:ℝ)*(2+f.b) := by linarith
  have low : 0 ≤ (Q:ℝ)*(2+f.b) := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hm₁ : (m:ℝ) ≤ (Q:ℝ)*(2+f.b) := Nat.floor_le low
  have hm₂ : (Q:ℝ)*(2+f.b) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have he : n+p ≤ m := Nat.le_floor (by push_cast; exact h₀)
  have hu : n+m ≤ 4*Q+p := by exact_mod_cast (show (n:ℝ)+m ≤ 4*Q+p by linarith)
  have ht : 2*n ≤ 4*Q := by omega
  have heq : f.base Q + p + n = m := by change m-p-n+p+n = m; omega
  have hr : (f.base Q:ℝ) + p + ∑ j, (f.mult Q j:ℝ) = m := by
    simpa [n] using congrArg (fun x : ℕ => (x:ℝ)) heq
  refine ⟨?_,?_,by unfold reserve; linarith,by unfold reserve; linarith⟩
  · simp only [Fintype.sum_option,capacity,← mul_sum]; exact Nat.sub_add_cancel ht
  · rintro (_|j)
    · simp only [asks,capacity,← mul_sum]; change f.base Q ≤ 4*Q-2*n; omega
    · exact (f.rounds j).1

lemma vote_eq (j : Fin p) (v : Cube p) : (f.votes Q v j:ℝ) = f.mult Q j +
    ((Q:ℝ)*f.a j - f.excess Q j)*bit (v j) := by
  cases h : v j <;> simp only [votes,h,↓reduceIte,Bool.false_eq_true,bit,excess]
  · ring
  · rw [Nat.cast_sub (f.rounds j).1]; push_cast; ring

lemma difference (v : Cube p) : (Q:ℝ)*(2+f.value v) - f.gain Q v =
    f.reserve Q - (∑ j, f.excess Q j) + ∑ j, f.excess Q j * (1+bit (v j)) := by
  unfold reserve value affine gain
  simp only [Nat.cast_add,Nat.cast_sum,f.vote_eq,sub_mul,mul_add,mul_one,sum_add_distrib,
    sum_sub_distrib,mul_sum,← mul_assoc]
  ring

lemma spare (hq : 2*p+1 ≤ Q) : 0 ≤ f.reserve Q - ∑ j, f.excess Q j := by
  have h := sum_le_sum (s := univ) (fun j _ => (f.rounds (Q := Q) j).2.2.le)
  simpa using sub_nonneg.mpr (h.trans (by simpa using (f.accounting hq).2.2.1))

lemma gap (hq : 2*p+1 ≤ Q) (v : Cube p) :
    (Q:ℝ)*(2+f.value v) - f.gain Q v ≤ 2*p+1 := by
  rw [difference]
  have he (j) : f.excess Q j * (1+bit (v j)) ≤ f.excess Q j + 1 := by
    have := (f.rounds (Q := Q) j).2; cases v j <;> norm_num [bit] <;> linarith
  have h := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  linarith [(f.accounting hq).2.2.2]

theorem correction (hq : 2*p+1 ≤ Q) (F : X → Form p) (s : Y → Cube p) :
    RankLE (fun x y => (Q:ℝ)*(2+(F x).value (s y)) - (F x).gain Q (s y)) (p+1) := by
  let l := fun x => (F x).reserve Q - ∑ j, (F x).excess Q j
  let a := fun j x => (F x).excess Q j
  let d := fun j y => 1 + bit (s y j)
  have h := RankLE.one l (fun _ : Y => 1) (fun x => (F x).spare hq) (by simp)
  have hh := RankLE.sum univ (fun j x y => a j x*d j y) (fun _ => 1)
    (fun j _ => RankLE.one _ _ (fun x => ((F x).rounds j).2.1)
      (fun y => by unfold d; cases s y j <;> norm_num [bit]))
  simp_rw [difference]
  simpa [l,a,d,add_comm] using h.add hh
end Form
end LPPCP.Frontier
