module

public import Lemmata.PerfectComm.Deterministic.Sweep

@[expose] public section

/-! A finite class of tests chosen *before* coloring. One code is a
vector of short lists of vertex names. The estimates remain valid if
the code is chosen adaptively from the resulting sample. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Tests
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated Sweep

variable {α : Type} [Fintype α] {F G : SimpleGraph α}
  {m n M : ℕ} {μ ν t : α → ℝ} {d : α → ℕ} {q p ρ η : ℝ} {b : Bool}
  {c : Slot} {A : α → Finset α} {U X : Finset α} {R : α → Finset ℕ}
  {l : Logbook α} {h : ℕ → Finset α}

abbrev Names (α : Type) [Fintype α] (m : ℕ) :=
  ↥(choices (univ : Finset α) (4*m+12))

abbrev Code (α : Type) [Fintype α] (m : ℕ) := Fin m → Names α m

theorem count (α : Type) [Fintype α] (m : ℕ) :
    Fintype.card (Bool × Code α m) ≤ 2*(Fintype.card α+1)^((4*m+12)*m) := by
  rw [Fintype.card_prod,Fintype.card_bool]
  apply Nat.mul_le_mul_left
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
  exact Nat.pow_le_pow_left (by simpa using choices_size (univ : Finset α) (4*m+12)) _

def decode (a : Code α m) (i : ℕ) : Finset α :=
  if hi : i < m then (a ⟨i,hi⟩).val else ∅

theorem rep (size : ∀ i < m, (h i).card ≤ 4*m+12) :
    ∃ a : Code α m, ∀ i < m, decode a i = h i := by
  refine ⟨fun i => ⟨h i,mem_choices.mpr ⟨subset_univ _,size _ i.isLt⟩⟩,?_⟩
  intro i hi
  simp [decode,hi]

def weight (ν t : α → ℝ) (x : α) := ν x * t x

def φ (F : SimpleGraph α) (q : ℝ) (t : α → ℝ) (d : α → ℕ)
    (m : ℕ) (h : ℕ → Finset α) (x : α) :=
  t x * q ^ min (d x) (remaining F h m x)

def test (F : SimpleGraph α) (q : ℝ) (t : α → ℝ) (d : α → ℕ) (m : ℕ)
    (a : Code α m) := φ F q t d m (decode a)

def Accurate (μ ν : α → ℝ) (F : SimpleGraph α) (q : ℝ) (t : α → ℝ) (d : α → ℕ)
    (m : ℕ) (ρ : ℝ) :=
  ∀ h : ℕ → Finset α, (∀ i < m, (h i).card ≤ 4*m+12) →
    |mean ν (φ F q t d m h) - mean μ (φ F q t d m h)| ≤ 4*ρ

def UnitWeight (t : α → ℝ) := ∀ x, 0 ≤ t x ∧ t x ≤ 1

omit [Fintype α] in
theorem term (pt : UnitWeight t) (pq : 0 < q) (sq : q ≤ 1) (x : α) (i : ℕ) :
    0 ≤ t x * q^i ∧ t x * q^i ≤ 1 :=
  ⟨mul_nonneg (pt x).1 (pow_nonneg pq.le _),
    (mul_le_mul_of_nonneg_right (pt x).2 (pow_nonneg pq.le _)).trans (by rw [one_mul]; exact pow_le_one₀ pq.le sq)⟩

theorem construct [Labels α] [Nonempty α]
    (s : Sample.Settings μ A ρ η M) (pm : 0 < M)
    (log : Real.log (Fintype.card (Bool × Code α m)) < M*ρ^2)
    (pt : UnitWeight t) (pq : 0 < q) (sq : q ≤ 1) (F : SimpleGraph α) (d : α → ℕ) :
    Accurate μ (Sample.measure μ A ρ M (test F q t d m)) F q t d m ρ := by
  intro h size
  obtain ⟨a,ha⟩ := rep size
  have eq : test F q t d m a = φ F q t d m h := by
    funext x
    simp only [test,φ,remaining,same ha F]
  rw [← eq]
  exact s.accurate pm log (fun _ x => term pt pq sq x _) a

omit [Fintype α] in
theorem start (small : ∀ x, d x ≤ m) (F : SimpleGraph α) (t : α → ℝ) (q : ℝ) :
    φ F q t d m (fun _ => ∅) = fun x => t x * q ^ d x := by
  funext x
  simp [φ,remaining,blocked,min_eq_left (small x)]

theorem charge (report : Report c G b X μ (weight ν t) p q R c.m U l h)
    (pq : 0 < q) (sq : q ≤ 1) (pn : NN ν) (pt : UnitWeight t)
    (valid : ∀ x, R x ⊆ range c.m) (matchR : ∀ x, ν x ≠ 0 → (R x).card = d x)
    {r : ℝ} (pr : 0 ≤ r) (tiny : c.m*r ≤ 1/17) (rate : 12*c.θ ≤ q*r) :
    mean ν (φ (color G b) q t d c.m h) ≤ (17/16:ℝ) * mean ν (fun x => t x * q ^ d x) := by
  let B := blocked (color G b) h c.m
  let u := weight ν t
  have nu : NN u := fun x => mul_nonneg (pn x) (pt x).1
  have loss (i : ℕ) (hi : i < c.m) :
      (∑ x, if i ∈ R x ∩ B x then MergeCheck.balance u q R B i x else 0) ≤
      q*r*∑ x, MergeCheck.balance u q R B i x := by
    let z := weights (color G b) u q R h i
    have eq : MergeCheck.balance u q R B i = z := snapshot hi.le
    rw [eq]
    have index : (univ.filter fun x => i ∈ R x ∩ B x) =
        members R i ∩ shadow (color G b) univ (h i) := by
      ext x
      simp only [members,mem_shadow,B,blocked,mem_filter,mem_inter,mem_range,hi,mem_univ,true_and]
    rw [← sum_filter,index]
    exact (report.charge i hi).trans (mul_le_mul_of_nonneg_right rate
      ((weights_nn nu pq _ _ _ _).pos univ))
  have sg := MergeCheck.sample_charge nu pq sq valid (B:=B)
    (fun _ => filter_subset ..) pr tiny loss
  have initial : (∑ x, u x * q^(R x).card) = mean ν (fun x => t x * q^d x) := by
    apply sum_congr rfl
    intro x _
    by_cases zero : ν x = 0
    · simp [u,weight,zero]
    · simp only [u,weight,matchR x zero,mul_assoc]
  have final : (∑ x, u x * q ^ MergeCheck.guaranteed (fun _ => range c.m) R B x) =
      mean ν (φ (color G b) q t d c.m h) := by
    apply sum_congr rfl
    intro x _
    by_cases zero : ν x = 0
    · simp [u,weight,zero]
    · simp only [u,weight,MergeCheck.guaranteed,matchR x zero,mul_assoc,φ,remaining,B]
  rwa [← initial,← final]

theorem transfer (report : Report c G b X μ (weight ν t) p q R c.m U l h)
    (pq : 0 < q) (sq : q ≤ 1) (pn : NN ν) (pt : UnitWeight t)
    (valid : ∀ x, R x ⊆ range c.m) (matchR : ∀ x, ν x ≠ 0 → (R x).card = d x)
    {r : ℝ} (pr : 0 ≤ r) (tiny : c.m*r ≤ 1/17) (rate : 12*c.θ ≤ q*r)
    (acc : Accurate μ ν (color G b) q t d c.m ρ) (small : ∀ x, d x ≤ c.m) (nn : 0 ≤ ρ) :
    mean μ (φ (color G b) q t d c.m h) ≤
      (17/16:ℝ)*mean μ (fun x => t x * q^d x) + 9*ρ := by
  have first := (abs_le.mp (acc (fun _ => ∅) (by simp))).2
  rw [start small] at first
  have last := (abs_le.mp (acc h report.names)).1
  have bound := charge report pq sq pn pt valid matchR pr tiny rate
  linarith only [first,last,bound,nn]

end Lemmata.PerfectComm.StabGen.Tests
