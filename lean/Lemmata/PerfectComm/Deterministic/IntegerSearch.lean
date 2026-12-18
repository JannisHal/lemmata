module

public import Lemmata.PerfectComm.Deterministic.Anchors

@[expose] public section

/-! A finite integer search for simultaneous upper and lower bounds on
sums over specified sets. Only the gap between exact and approximate
feasibility matters. Each adjustment reduces the squared distance to
any exact solution. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical
variable {α : Type}

namespace Grid
variable [Fintype α] {C R : Finset (Finset α)} {Q : ℕ} {f g : α → ℕ}

def Fits (C R : Finset (Finset α)) (Q k : ℕ) (f : α → ℕ) : Prop :=
  (∀ K ∈ C, ∑ x ∈ K, f x ≤ Q+k) ∧ (∀ K ∈ R, Q ≤ (∑ x ∈ K, f x) + k)

def dist (f g : α → ℕ) : ℤ := ∑ x, ((f x:ℤ) - g x)^2

def raiseOn (K : Finset α) (f : α → ℕ) (x : α) := if x ∈ K then f x + 1 else f x

def lowerOn (K : Finset α) (f : α → ℕ) (x : α) := if x ∈ K then f x - 1 else f x

theorem dist_nn (f g : α → ℕ) : 0 ≤ dist f g := sum_nonneg (fun _ _ => sq_nonneg _)

theorem dist_init (lim : ∀ x, g x ≤ Q) :
    dist (fun _ => 0) g ≤ (Fintype.card α : ℤ)*Q^2 := by
  have sm (x : α) (_ : x ∈ univ) : ((↑(0:ℕ):ℤ) - g x)^2 ≤ (Q:ℤ)^2 := by
    simp only [Nat.cast_zero, zero_sub, neg_sq]
    exact_mod_cast Nat.pow_le_pow_left (lim x) 2
  simpa only [dist, sum_const,card_univ,nsmul_eq_mul] using sum_le_sum sm

theorem drop (K : Finset α) (f g u : α → ℕ) (e : α → ℤ)
    (out : ∀ x ∉ K, u x = f x)
    (inK : ∀ x ∈ K, ((u x:ℤ) - g x)^2 - ((f x:ℤ) - g x)^2 ≤ 2*e x + 1)
    (dec : (∑ x ∈ K, e x) + Fintype.card α < 0) :
    dist u g < dist f g := by
  rw [← sub_neg,dist,dist,← sum_sub_distrib,
    ← sum_subset (subset_univ K) (by intro x _ no; simp [out x no])]
  apply (sum_le_sum inK).trans_lt
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have bd : (K.card:ℤ) ≤ Fintype.card α := by exact_mod_cast card_le_univ K
  omega

theorem drop_raise {K : Finset α}
    (lo : (∑ x ∈ K, f x) + Fintype.card α < ∑ x ∈ K, g x) :
    dist (raiseOn K f) g < dist f g := by
  apply drop K _ _ _ (fun x => (f x:ℤ) - g x)
  · intro x no; simp [raiseOn,no]
  · intro x hx
    simp only [raiseOn,hx,↓reduceIte,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  · rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
    omega

theorem drop_lower {K : Finset α}
    (hi : (∑ x ∈ K, g x) + Fintype.card α < ∑ x ∈ K, f x) :
    dist (lowerOn K f) g < dist f g := by
  apply drop K _ _ _ (fun x => (g x:ℤ) - f x)
  · intro x no; simp [lowerOn,no]
  · intro x hx
    simp only [lowerOn,hx,↓reduceIte]
    by_cases zero : f x = 0
    · simp [zero]; omega
    · rw [Nat.cast_sub (by omega : 1 ≤ f x),Nat.cast_one]
      exact le_of_eq (by ring)
  · rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
    omega

variable [Labels α]

def step (C R : Finset (Finset α)) (Q : ℕ) (f : α → ℕ) : α → ℕ :=
  let H := C.filter fun K => Q + Fintype.card α < ∑ x ∈ K, f x
  let L := R.filter fun K => (∑ x ∈ K, f x) + Fintype.card α < Q
  if e : H.Nonempty then lowerOn (least H e) f
  else if e : L.Nonempty then raiseOn (least L e) f
  else f

theorem progress (feas : Fits C R Q 0 g) (f : α → ℕ) :
    dist (step C R Q f) g < dist f g ∨
      step C R Q f = f ∧ Fits C R Q (Fintype.card α) f := by
  unfold step
  dsimp only
  split
  next e =>
    obtain ⟨mem,hi⟩ := mem_filter.mp (least_mem _ e)
    have h := feas.1 _ mem
    exact .inl (drop_lower (by omega))
  next e =>
    split
    next d =>
      obtain ⟨mem,lo⟩ := mem_filter.mp (least_mem _ d)
      have h := feas.2 _ mem
      exact .inl (drop_raise (by omega))
    next d =>
      exact .inr ⟨rfl,fun K hk => le_of_not_gt fun h => e ⟨K,mem_filter.mpr ⟨hk,h⟩⟩,
        fun K hk => le_of_not_gt fun h => d ⟨K,mem_filter.mpr ⟨hk,h⟩⟩⟩

def iterate (C R : Finset (Finset α)) (Q : ℕ) : ℕ → (α → ℕ) → α → ℕ
  | 0,f => f
  | m+1,f => iterate C R Q m (step C R Q f)

def solve (C R : Finset (Finset α)) (Q : ℕ) :=
  iterate C R Q (Fintype.card α * Q^2 + 1) (fun _ => 0)

theorem iterate_fits (feas : Fits C R Q 0 g) (m : ℕ) (f : α → ℕ) (ht : dist f g < m) :
    Fits C R Q (Fintype.card α) (iterate C R Q m f) := by
  induction m generalizing f with
  | zero => exact False.elim ((not_lt_of_ge (dist_nn f g)) (by simpa using ht))
  | succ m ih =>
    rw [iterate]
    rcases progress feas f with h | ⟨eq,ok⟩
    · exact ih _ (by omega)
    rw [eq]
    suffices ht : ∀ i, iterate C R Q i f = f from (ht m).symm ▸ ok
    intro i
    induction i with
    | zero => rfl
    | succ i e => rw [iterate,eq,e]

theorem complete (feas : Fits C R Q 0 g) (lim : ∀ x, g x ≤ Q) :
    Fits C R Q (Fintype.card α) (solve C R Q) := by
  refine iterate_fits feas _ _ ?_
  push_cast
  linarith only [dist_init lim]

theorem iterate_bound (C R : Finset (Finset α)) (Q m t : ℕ) (f : α → ℕ) (b : ∀ x, f x ≤ t) :
    ∀ x, iterate C R Q m f x ≤ t+m := by
  induction m generalizing t f with
  | zero => exact b
  | succ m ih =>
    rw [iterate,show t+m.succ = t+1+m by omega]
    apply ih
    intro x
    specialize b x
    unfold step
    split
    · unfold lowerOn; split <;> omega
    · split
      · unfold raiseOn; split <;> omega
      · omega

end Grid
end Lemmata.PerfectComm.StabGen
