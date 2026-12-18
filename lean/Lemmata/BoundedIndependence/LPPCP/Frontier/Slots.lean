module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Probe
public import Lemmata.BoundedIndependence.LPPCP.Frontier.Grid

/-! Turn integer budgets into a common list of actual unweighted equations.
The extra bit for the constant feature is checked against zero at its own
slots: even the constant left side never has to change its answer. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
open Quadratic
variable {p b N h Q : ℕ} {W : Cube p → Prop}

namespace Probe
variable (P : Probe W h N)

abbrev Batch (h N : ℕ) := Option (Option (Fin h)) × Fin N

def extend {V : Type} : LHS V → LHS (Option V)
  | .zero => .zero
  | .unary a => .unary (some a)
  | .quadratic a b c => .quadratic (some a) (some b) (some c)

lemma evaluation {V : Type} (x : Option V → Bool) (t : LHS V) :
    (extend t).value x = t.value (x ∘ some) := by cases t <;> rfl

def block (j : Option (Fin p)) (a : Bool) : Batch h N → Equation (Option P.V)
  | (none,_) => (.unary (j.map P.pin),a)
  | (some none,_) => if j = none then (.unary none,false) else skipEq _
  | (some (some _),i) => match j with
    | none => skipEq _
    | some k => (extend (P.test k i),P.rhs k i)

def value (v : Cube p) (j : Option (Fin p)) (a : Bool) := val (a ^^ j.elim false v)

def score (x : Option P.V → Bool) (j : Option (Fin p)) (a : Bool) :=
  ∑ r, loss x (P.block j a r)

lemma zero (x : Option P.V → Bool) (a : Bool) : P.score x none a =
    (N:ℝ)*val (a ^^ x none) + N*val (x none) := by
  cases a <;> cases hx : x none <;>
    simp [score,Fintype.sum_prod_type,Fintype.sum_option,block,loss,skipEq,LHS.value,val,hx]

lemma some_eq (x : Option P.V → Bool) (j : Fin p) (a : Bool) : P.score x (some j) a =
    (N:ℝ)*val (a ^^ x (some (P.pin j))) + h*∑ i, loss (x ∘ some) (P.test j i,P.rhs j i) := by
  simp only [score,Fintype.sum_prod_type,Fintype.sum_option,block,Option.map_some,reduceCtorEq,
    ↓reduceIte,skip_loss,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,zero_add]
  simp only [loss,evaluation]; rfl

lemma honest (v : Cube p) (hv : W v) : ∃ x, ∀ j a, P.score x j a = (N:ℝ)*value v j a := by
  obtain ⟨w,rfl,hw⟩ := P.yes v hv
  let x : Option P.V → Bool := fun i => i.elim false w
  refine ⟨x,?_⟩; rintro (_|j) a
  · simp [P.zero,x,value,val]
  · rw [P.some_eq,show x ∘ some = w from rfl,hw,mul_zero,add_zero]; rfl

lemma sound (x : Option P.V → Bool) : ∃ v, W v ∧ ∀ j a, (N:ℝ)*value v j a ≤ P.score x j a := by
  obtain ⟨v,hv,he⟩ := P.no (x ∘ some)
  refine ⟨v,hv,?_⟩; rintro (_|j) a
  · rw [P.zero]; cases a <;> cases x none <;> simp [value,val]
  · rw [P.some_eq]; by_cases hj : (x ∘ some) (P.pin j) = v j
    · unfold value; rw [Option.elim_some,← hj]; apply le_add_of_nonneg_right
      exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => val_nn _))
    · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (val_nn _)))
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (val_le _)).trans (he j hj)

lemma fixed (j : Option (Fin p)) (a b : Bool) (i : Batch h N) :
    (P.block j a i).1 = (P.block j b i).1 ∧
    ((P.block j a i).2 ≠ (P.block j b i).2 → ∃ t, (P.block j a i).1 = .unary t) := by
  rcases i with ⟨_|⟨_|_⟩,_⟩ <;> simp [block]
end Probe

namespace Form
variable (f : Form p)

abbrev Pool (d : Option (Fin p) → ℕ) := Σ j, Fin (d j)

def listOf (d : Option (Fin p) → ℕ) (hd : ∑ i, d i = 4*Q) : Fin (4*Q) ≃ Pool d :=
  Fintype.equivOfCardEq (by simp [Pool,hd])

def index (hq : 2*p+1 ≤ Q) := listOf (f.capacity Q) (f.accounting hq).1

def entry (hq : 2*p+1 ≤ Q) (i : Fin (4*Q)) := (f.index hq i).1

def ask (hq : 2*p+1 ≤ Q) (i : Fin (4*Q)) := decide ((f.index hq i).2.val < f.asks Q (f.entry hq i))

lemma same {f' : Form p} (hq : 2*p+1 ≤ Q) (ha : f.A = f'.A) (i : Fin (4*Q)) :
    f.entry hq i = f'.entry hq i := by
  have hd : f.capacity Q = f'.capacity Q := by funext j; cases j <;> simp [capacity,mult,ha]
  have aux (d d' : Option (Fin p) → ℕ) (h : d = d') (u : ∑ i, d i = 4*Q) (v : ∑ i, d' i = 4*Q) :
      (listOf d u i).1 = (listOf d' v i).1 := by subst d'; rfl
  exact aux _ _ hd _ _

lemma prefix_count {m n : ℕ} (hm : m ≤ n) :
    (∑ i : Fin n, val (decide (i.val < m))) = m := by
  have he : (univ.filter (fun i : Fin n => i.val < m)).card = m := by
    let e : Fin m ↪ Fin n := Fin.castLEEmb hm
    have hl : univ.filter (fun i : Fin n => i.val < m) = univ.map e := by
      ext i; simp only [mem_filter,mem_univ,true_and,mem_map]
      constructor
      · intro hi; exact ⟨⟨i.val,hi⟩,rfl⟩
      · rintro ⟨a,rfl⟩; exact a.isLt
    rw [hl,card_map,card_univ,Fintype.card_fin]
  simpa [val] using congrArg (fun n : ℕ => (n:ℝ)) he

lemma slot_sum (hq : 2*p+1 ≤ Q) (v : Cube p) :
    (∑ i, Probe.value v (f.entry hq i) (f.ask hq i)) = f.gain Q v := by
  let F (i : Pool (f.capacity Q)) := Probe.value v i.1 (decide (i.2.val < f.asks Q i.1))
  change (∑ i, F (f.index hq i)) = _
  rw [(f.index hq).sum_comp F,Fintype.sum_sigma,Fintype.sum_option]
  have he (j : Fin p) : (∑ i, F ⟨some j,i⟩) = f.votes Q v j := by
    have hm := (f.rounds (Q := Q) j).1
    change (∑ i : Fin (2*f.mult Q j), val (decide (i.val < f.pos Q j) ^^ v j)) = _
    cases hj : v j
    · simpa [votes,hj] using prefix_count hm
    · have hnot (a : Bool) : val (a ^^ true) = 1-val a := by cases a <;> norm_num [val]
      simp only [hj,hnot,sum_sub_distrib,votes,
        prefix_count hm,↓reduceIte,Nat.cast_sub hm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one]
  have hc : (∑ i, F ⟨none,i⟩) = f.base Q := by
    simpa [F,Probe.value,asks] using prefix_count ((f.accounting hq).2.1 none)
  simp only [he,hc,gain,Nat.cast_add,Nat.cast_sum]
end Form
end LPPCP.Frontier
