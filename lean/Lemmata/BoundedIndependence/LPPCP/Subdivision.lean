module

public import Lemmata.BoundedIndependence.LPPCP.Family
public import Mathlib.Algebra.BigOperators.Fin

/-! Proposition 8. An odd ladder with two rails has an especially simple honest
encoding. Each rung has two new rail bits and a shared bit. The two propagation
checks have zero RHS. Only the last check sees the old RHS. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Subdivision
variable {n m k L : ℕ} {A : System n m}

abbrev Var (n m k : ℕ) := Fin n ⊕ Fin m × Fin k × Fin 3
abbrev Local (k : ℕ) := Option (Fin k × Bool)
abbrev Row (m k : ℕ) := Fin m × Local k
abbrev Bits (n m k : ℕ) := Var n m k → Bool

lemma variable_count (n m k : ℕ) : Fintype.card (Var n m k) = n + m*(3*k) := by
  simp [Var, Nat.mul_comm k]
lemma equations (m k : ℕ) : Fintype.card (Row m k) = m*(2*k+1) := by
  simp [Row,Local,Nat.mul_comm k]

structure Pins (A : System n m) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  c : Fin m → Fin n
  ab : ∀ i, a i ≠ b i
  ac : ∀ i, a i ≠ c i
  bc : ∀ i, b i ≠ c i
  row : ∀ i, A i = {a i,b i,c i}

lemma pins_exist (h : Regular3Xor A L) : Nonempty (Pins A) := by
  choose a b c hab hac hbc he using fun i => card_eq_three.mp (h.arity i)
  exact ⟨⟨a,b,c,hab,hac,hbc,he⟩⟩

structure Triple (α : Type) where
  x : α
  y : α
  z : α

def Triple.distinct {α : Type} (t : Triple α) := t.x ≠ t.y ∧ t.x ≠ t.z ∧ t.y ≠ t.z

def Triple.read {α : Type} (t : Triple α) (w : α → Bool) := (w t.x ^^ w t.y) ^^ w t.z

def Triple.sum {α : Type} (t : Triple α) (f : α → ℕ) := f t.x + f t.y + f t.z

variable (P : Pins A)

def rail (i : Fin m) (b : Bool) : Fin (k+1) → Var n m k :=
  Fin.cases (.inl (if b then P.b i else P.a i)) (fun j => .inr (i,j,if b then 1 else 0))

def check (r : Row m k) : Triple (Var n m k) :=
  match r with
  | (i,none) => ⟨rail P i false (Fin.last k), rail P i true (Fin.last k), .inl (P.c i)⟩
  | (i,some (j,b)) => ⟨rail P i b j.castSucc, rail P i b j.succ, .inr (i,j,2)⟩

private lemma rails_distinct (i : Fin m) (j : Fin (k+1)) :
    (Triple.mk (rail P i false j) (rail P i true j) (.inl (P.c i))).distinct := by
  cases j using Fin.cases <;> simp [rail,Triple.distinct,P.ab,P.ac,P.bc]

lemma check_distinct (r : Row m k) : (check P r).distinct := by
  rcases r with ⟨i,_|⟨j,b⟩⟩
  · exact rails_distinct P _ _
  · have he (l : Fin (k+1)) (h : l.val = j.val) :
        (Triple.mk (rail P i b l) (rail P i b j.succ) (.inr (i,j,2))).distinct := by
      cases l using Fin.cases with
      | zero => cases b <;> simp [rail,Triple.distinct]
      | succ l =>
        have hne : l ≠ j := by intro hl; subst l; simp at h
        cases b <;> simp [rail,Triple.distinct,hne]
    exact he j.castSucc rfl

/-- The incidence identity, valid also for weighted counts of occurrences. -/
lemma local_count (i : Fin m) (f : Var n m k → ℕ) :
    (∑ e : Local k, (check P (i,e)).sum f) =
      f (.inl (P.a i)) + f (.inl (P.b i)) + f (.inl (P.c i)) +
        2*(∑ j : Fin k, ∑ b : Fin 3, f (.inr (i,j,b))) := by
  have hr (b : Bool) :
      (∑ j : Fin k, f (rail P i b j.castSucc)) + f (rail P i b (Fin.last k)) =
      f (.inl (if b then P.b i else P.a i)) + ∑ j : Fin k, f (.inr (i,j,if b then 1 else 0)) := by
    rw [← Fin.sum_univ_castSucc (fun j => f (rail P i b j)), Fin.sum_univ_succ]
    simp [rail]
  have he := hr false; have he' := hr true
  simp only [Bool.false_eq_true, ite_false, ite_true] at he he'
  have hs (j : Fin k) (b : Bool) : rail P i b j.succ = Sum.inr (i,j,if b then 1 else 0) := by simp [rail]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, check, Triple.sum, hs, Bool.false_eq_true, ite_false, ite_true,
    Fin.sum_univ_three, sum_add_distrib]
  omega

lemma occurrence (hA : Regular3Xor A L) (q : Var n m k) :
    ∑ r : Row m k, (check P r).sum (fun w => if q = w then 1 else 0) ≤ max L 2 := by
  rw [Fintype.sum_prod_type]; simp_rw [local_count P]
  cases q with
  | inl z =>
    apply le_trans _ (le_max_left _ _)
    rw [← hA.occurrence z,card_filter]; apply sum_le_sum; intro i _
    simp only [P.row, mem_insert,mem_singleton,Sum.inl.injEq,Sum.inl_ne_inr,ite_false,
      sum_const_zero,mul_zero,add_zero]
    have := P.ab i; have := P.ac i; have := P.bc i
    split_ifs <;> grind
  | inr z =>
    simp only [Sum.inr_ne_inl,ite_false,add_zero,zero_add,Sum.inr.injEq,← mul_sum]
    have he : (∑ i, ∑ j, ∑ b, if z = (i,j,b) then (1:ℕ) else 0) = 1 := by
      simpa only [Fintype.sum_prod_type] using
        (show (∑ j : Fin m × Fin k × Fin 3, if z = j then (1:ℕ) else 0) = 1 by simp)
    rw [he,mul_one]; exact le_max_right _ _

/-- Honest solutions copy each rail and set the shared bit of every rung to zero. -/
def encode (k : ℕ) (y : Cube n) : Bits n m k
  | .inl i => y i
  | .inr (i,_,b) => if b=0 then y (P.a i) else if b=1 then y (P.b i) else false

lemma rail_encode (y : Cube n) (i : Fin m) (b : Bool) (j : Fin (k+1)) :
    encode P k y (rail P i b j) = y (if b then P.b i else P.a i) := by
  cases j using Fin.cases <;> cases b <;> simp [rail,encode]

def insertRhs (b : Cube m) (r : Row m k) : Bool := match r.2 with | none => b r.1 | some _ => false

lemma eval_pins (y : Cube n) (i : Fin m) :
    eval A y i = ((y (P.a i) ^^ y (P.b i)) ^^ y (P.c i)) := by
  apply bit_inj
  simp [eval,chi,P.row,P.ab,P.ac,P.bc]

lemma check_encode (y : Cube n) (r : Row m k) :
    (check P r).read (encode P k y) = insertRhs (eval A y) r := by
  rcases r with ⟨i,_|⟨j,b⟩⟩ <;>
    simp only [check,Triple.read,insertRhs,rail_encode] <;> simp [encode,eval_pins P]

private lemma rung (x x' y y' z b : Bool) :
    val (b ^^ (x ^^ y)) ≤ val (b ^^ (x' ^^ y')) +
      (val ((y ^^ y') ^^ z) + val ((x ^^ x') ^^ z)) := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> cases z <;> cases b <;> norm_num [val]

/-- The number of failures against the RHS obtained by inserting at the last checks. -/
def count (b : Cube m) (w : Bits n m k) :=
  ∑ r : Row m k, val (insertRhs b r ^^ (check P r).read w)

lemma count_encode (k : ℕ) (b : Cube m) (y : Cube n) :
    count P b (encode P k y) = wt (rhs A b y) := by
  simp only [count,check_encode,Fintype.sum_prod_type,Fintype.sum_option]
  simp [insertRhs,val,wt,rhs,xor]

lemma count_lower (b : Cube m) (w : Bits n m k) :
    wt (rhs A b (fun j => w (.inl j))) ≤ count P b w := by
  rw [count, Fintype.sum_prod_type]; apply sum_le_sum; intro i _
  let f := fun j : Fin (k+1) => val ((b i ^^ w (.inl (P.c i))) ^^
    (w (rail P i false j) ^^ w (rail P i true j)))
  let g := fun j : Fin k => val ((check P (i,some (j,true))).read w) +
    val ((check P (i,some (j,false))).read w)
  have he (j : Fin k) : f j.castSucc ≤ f j.succ + g j := rung _ _ _ _ _ _
  have h := sum_le_sum (s := univ) (fun j _ => he j)
  rw [sum_add_distrib] at h
  have ht := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have hl : f 0 ≤ f (Fin.last k) + ∑ j, g j := by linarith
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,insertRhs,Bool.false_xor]
  have hh (j : Fin (k+1)) : f j = val (b i ^^ ((w (rail P i false j) ^^ w (rail P i true j)) ^^
      w (.inl (P.c i)))) := by
    unfold f; rw [Bool.xor_assoc, Bool.xor_comm (w (.inl (P.c i)))]
  rw [hh,hh] at hl
  rw [rhs,xor,eval_pins P]
  exact hl

/-- Rows of the new matrix are indexed by *all* translates of the inserted RHS. -/
def violations (b : Cube m) (x y : Bits n m k) :=
  ∑ r : Row m k, val ((insertRhs b r ^^ (check P r).read x) ^^ (check P r).read y)

lemma violations_eq (b : Cube m) (x y : Bits n m k) :
    violations P b x y = count P b (fun i => x i ^^ y i) := by
  apply sum_congr rfl; intro r _
  simp only [Triple.read]; congr 1; apply bit_inj; simp only [bit_xor]; ring

lemma violations_encode (k : ℕ) (b : Cube m) (x y : Cube n) :
    violations P b (encode P k x) (encode P k y) = wt (rhs A b (xor x y)) := by
  rw [violations_eq, ← count_encode P k b (xor x y)]
  congr 1; funext j
  rcases j with i|⟨i,l,c⟩
  · rfl
  · fin_cases c <;> simp [encode,xor]

lemma minimum {b : Cube m} {d : ℝ} (hd : Minimum A b d) (x : Bits n m k) :
    (∀ y, d ≤ violations P b x y) ∧ ∃ y, violations P b x y = d := by
  constructor
  · intro y; rw [violations_eq]; exact le_trans (hd.1 _) (count_lower P _ _)
  · obtain ⟨z,hz⟩ := hd.2
    refine ⟨fun i => x i ^^ encode P k z i,?_⟩
    rw [violations_eq]
    simp only [show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide, count_encode,hz]

/-- Proposition 8, rank transfer for the whole new coset. -/
theorem subdivide (k : ℕ) {b : Cube m} {η R : ℝ} (hr : RankLB (cosetSlack A b η) R) :
    RankLB (fun x y : Bits n m k => violations P b x y / (Fintype.card (Row m k)) - η/(2*k+1:ℝ)) R := by
  intro r h
  have he := (h.restrict (encode P k) (encode P k)).scale (show (0:ℝ) ≤ 2*k+1 by positivity)
  apply hr r
  convert he using 1
  funext x y
  rw [violations_encode,equations]; push_cast
  unfold cosetSlack
  rw [div_mul_eq_div_div, ← sub_div, mul_div_cancel₀ _ (by positivity)]
end LPPCP.Subdivision
