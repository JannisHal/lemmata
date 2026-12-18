module

public import Lemmata.BoundedIndependence.CSP.Problems
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The thresholds of Appendix A cannot be improved on these instance families: one linear
formulation in the local-assignment variables reaches factor `2` for Max-3-XOR and `8/7` for
Max-3-SAT, for all right-hand sides, respectively all zero-one clause weights, simultaneously.
Variables `μ p ≥ 0` for every local assignment `p` and `∑_σ μ ⟨i,σ⟩ ≤ 1` for every equation `i`;
an assignment is represented by the indicator vector of its local assignments. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
set_option linter.unusedSectionVars false
namespace CSP
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

section Counting

/-- Half of all global assignments give a nonempty scope a prescribed parity. -/
lemma half_global {U : Finset V} (v0 : V) (hv0 : v0 ∈ U) (c : Bool) :
    (univ.filter fun y : Cube V => parity U y = c).card * 2 = 2 ^ Fintype.card V := by
  let fl : Cube V → Cube V := fun y => fun v => y v ^^ decide (v = v0)
  have inv : ∀ y, fl (fl y) = y := by
    intro y; funext v; simp only [fl]; cases y v <;> cases decide (v = v0) <;> rfl
  have hp : parity U (fun v => decide (v = v0)) = true := by
    have hs : ∑ v ∈ U, (decide (v = v0)).toNat = 1 := by
      rw [sum_eq_single_of_mem v0 hv0]
      · simp
      · intro w _ hw; simp [hw]
    simp [parity, hs]
  have hflip : ∀ y, parity U (fl y) = !parity U y := by
    intro y; simp only [fl]; rw [sum_xor, hp]; cases parity U y <;> rfl
  have hsame : (univ.filter fun y : Cube V => parity U y = c).card =
      (univ.filter fun y : Cube V => parity U y = !c).card := by
    refine card_nbij' fl fl ?_ ?_ (fun y _ => inv y) (fun y _ => inv y)
    · intro y hy
      rw [mem_coe, mem_filter] at hy ⊢
      exact ⟨mem_univ _, by rw [hflip, hy.2]⟩
    · intro y hy
      rw [mem_coe, mem_filter] at hy ⊢
      exact ⟨mem_univ _, by rw [hflip, hy.2, Bool.not_not]⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Cube V)))
    (fun y => parity U y = c)
  have hneg : (univ.filter fun y : Cube V => ¬ parity U y = c) =
      univ.filter fun y => parity U y = !c := by
    refine filter_congr fun y _ => ?_
    cases c <;> simp
  rw [hneg, ← hsame, card_univ, Fintype.card_fun, Fintype.card_bool] at hsum
  omega

/-- The assignments with prescribed values on a scope all have the same number. -/
lemma fiber_card_eq (S : I → Finset V) (i : I) (σ τ : S i → Bool) :
    (univ.filter fun y : Cube V => restrict S y i = σ).card =
      (univ.filter fun y : Cube V => restrict S y i = τ).card := by
  let e : Cube V := extend (fun w => σ w ^^ τ w)
  let fl : Cube V → Cube V := fun y => fun v => y v ^^ e v
  have inv : ∀ y, fl (fl y) = y := by
    intro y; funext v; simp only [fl]; cases y v <;> cases e v <;> rfl
  have hr : ∀ y, restrict S (fl y) i = fun w => restrict S y i w ^^ (σ w ^^ τ w) := by
    intro y; funext w; simp [fl, e, restrict, extend, w.2]
  refine card_nbij' fl fl ?_ ?_ (fun y _ => inv y) (fun y _ => inv y)
  · intro y hy
    rw [mem_coe, mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [hr, hy.2]; funext w; cases σ w <;> cases τ w <;> rfl
  · intro y hy
    rw [mem_coe, mem_filter] at hy ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [hr, hy.2]; funext w; cases σ w <;> cases τ w <;> rfl

/-- A scope with three variables takes prescribed values on one eighth of the assignments. -/
lemma fiber_card (S : I → Finset V) (i : I) (h3 : (S i).card = 3) (σ : S i → Bool) :
    (univ.filter fun y : Cube V => restrict S y i = σ).card * 8 = 2 ^ Fintype.card V := by
  have hsum : ∑ τ : S i → Bool, (univ.filter fun y : Cube V => restrict S y i = τ).card =
      Fintype.card (Cube V) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun y => restrict S y i)
      (t := univ) (fun _ _ => mem_univ _)]
  simp only [fiber_card_eq S i _ σ, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, h3, smul_eq_mul] at hsum
  linarith

end Counting

section Formulation
variable (S : I → Finset V)

/-- The linear functional with coefficients `c`. -/
def wlin (c : Pattern S → ℝ) : (Pattern S → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ p, c p * x p
  map_add' x z := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun p _ => by ring

lemma wlin_apply (c x : Pattern S → ℝ) : wlin S c x = ∑ p, c p * x p := rfl

/-- The inequalities: `μ p ≥ 0` for every local assignment and `1 - ∑_σ μ ⟨i,σ⟩ ≥ 0` for every
equation. -/
def ineq : Pattern S ⊕ I → (Pattern S → ℝ) →ᵃ[ℝ] ℝ
  | Sum.inl p => (LinearMap.proj p : (Pattern S → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  | Sum.inr i => AffineMap.const ℝ (Pattern S → ℝ) (1:ℝ) -
      (wlin S (fun p => if p.1 = i then 1 else 0)).toAffineMap

/-- The point of an assignment: the indicator vector of its local assignments. -/
def point (y : Cube V) : Pattern S → ℝ := fun p => if restrict S y p.1 = p.2 then 1 else 0

/-- Weighted sums at a point pick the local assignment of each equation. -/
lemma wlin_point (c : Pattern S → ℝ) (y : Cube V) :
    wlin S c (point S y) = ∑ i, c ⟨i, restrict S y i⟩ := by
  rw [wlin_apply, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (restrict S y i)]
  · simp [point]
  · intro σ _ hσ; simp [point, Ne.symm hσ]
  · simp

lemma ineq_inl (p : Pattern S) (x : Pattern S → ℝ) : ineq S (Sum.inl p) x = x p := rfl

lemma ineq_inr (i : I) (x : Pattern S → ℝ) :
    ineq S (Sum.inr i) x = 1 - ∑ σ : S i → Bool, x ⟨i,σ⟩ := by
  change 1 - wlin S _ x = _
  rw [wlin_apply, Fintype.sum_sigma, sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma point_mem (y : Cube V) : point S y ∈ polyhedron ⊤ (ineq S) := by
  refine ⟨AffineSubspace.mem_top _ _ _, ?_⟩
  rintro (p | i)
  · rw [ineq_inl]; unfold point; split <;> norm_num
  · rw [ineq_inr]
    have : ∑ σ : S i → Bool, point S y ⟨i,σ⟩ = 1 := by
      rw [sum_eq_single (restrict S y i)]
      · simp [point]
      · intro σ _ hσ; simp [point, Ne.symm hσ]
      · simp
    rw [this]; norm_num

lemma mass_le {x : Pattern S → ℝ} (hx : x ∈ polyhedron ⊤ (ineq S)) :
    (∀ p, 0 ≤ x p) ∧ ∀ i, ∑ σ : S i → Bool, x ⟨i,σ⟩ ≤ 1 := by
  refine ⟨fun p => ?_, fun i => ?_⟩
  · have := hx.2 (Sum.inl p); rwa [ineq_inl] at this
  · have := hx.2 (Sum.inr i); rw [ineq_inr] at this; linarith

/-- Coefficients of a right-hand side: the indicator of the satisfying local assignments. -/
def xorCoeff (b : Cube I) (p : Pattern S) : ℝ := if p ∈ accept S b then 1 else 0

/-- Coefficients of a clause set: the number of its clauses on the scope that a local
assignment satisfies. -/
def satCoeff (W : Finset (Pattern S)) (p : Pattern S) : ℝ :=
  ((W.filter fun q => ∃ h : q.1 = p.1, p.2 ≠ h ▸ q.2)).card

lemma xor_point (b : Cube I) (y : Cube V) :
    wlin S (xorCoeff S b) (point S y) = sat S b y := by
  rw [wlin_point, sat]
  simp only [xorCoeff, accept, mem_filter, mem_univ, true_and, parity_restrict]
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases h : parity (S i) y = b i
  · simp [h]
  · have h' : ¬ b i = parity (S i) y := fun e => h e.symm
    simp [h, h']

lemma sat_point (W : Finset (Pattern S)) (y : Cube V) :
    wlin S (satCoeff S W) (point S y) = clauses S W y := by
  rw [wlin_point, clauses]
  simp only [satCoeff]
  have he : (W.filter fun p => restrict S y p.1 ≠ p.2).card =
      ∑ i, ((W.filter fun q => ∃ h : q.1 = i, restrict S y i ≠ h ▸ q.2)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun q : Pattern S => q.1) (t := univ)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ext ⟨j, σ⟩
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hq, hne⟩, rfl⟩; exact ⟨hq, rfl, hne⟩
    · rintro ⟨hq, rfl, hne⟩; exact ⟨⟨hq, hne⟩, rfl⟩
  rw [he]; push_cast; rfl

lemma xor_le {x : Pattern S → ℝ} (hx : x ∈ polyhedron ⊤ (ineq S)) (b : Cube I) :
    wlin S (xorCoeff S b) x ≤ Fintype.card I := by
  obtain ⟨hn, hs⟩ := mass_le S hx
  rw [wlin_apply]
  calc ∑ p, xorCoeff S b p * x p ≤ ∑ p, x p := by
        refine sum_le_sum fun p _ => ?_
        unfold xorCoeff; split
        · simp
        · simp [hn p]
    _ = ∑ i, ∑ σ : S i → Bool, x ⟨i,σ⟩ := Fintype.sum_sigma _
    _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => hs i
    _ = Fintype.card I := by simp

lemma sat_le {x : Pattern S → ℝ} (hx : x ∈ polyhedron ⊤ (ineq S)) (W : Finset (Pattern S)) :
    wlin S (satCoeff S W) x ≤ W.card := by
  obtain ⟨hn, hs⟩ := mass_le S hx
  let n : I → ℝ := fun i => ((W.filter fun q => q.1 = i)).card
  have hc : ∀ p : Pattern S, satCoeff S W p ≤ n p.1 := by
    intro p
    unfold satCoeff n
    exact_mod_cast card_le_card (fun q hq => by rw [mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.fst⟩)
  rw [wlin_apply]
  calc ∑ p, satCoeff S W p * x p ≤ ∑ p, n p.1 * x p :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hc p) (hn p)
    _ = ∑ i, n i * ∑ σ : S i → Bool, x ⟨i,σ⟩ := by rw [Fintype.sum_sigma]; simp [mul_sum]
    _ ≤ ∑ i, n i * 1 := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg _)
    _ = W.card := by
        simp only [mul_one, n]
        exact_mod_cast (card_eq_sum_card_fiberwise (f := fun q : Pattern S => q.1) (t := univ)
          (fun _ _ => mem_univ _)).symm
end Formulation

section Optima
variable {S : I → Finset V}

/-- A uniformly random assignment satisfies half of the equations, so the optimum of every
right-hand side is at least half the number of equations. -/
lemma opt_ge_half (hne : ∀ i, (S i).Nonempty) (b : Cube I) :
    (Fintype.card I : ℝ) / 2 ≤ opt S b := by
  have hi : ∀ i, ((univ.filter fun y : Cube V => b i = parity (S i) y).card : ℝ) =
      2 ^ Fintype.card V / 2 := by
    intro i
    obtain ⟨v0, hv0⟩ := hne i
    have h := half_global (U := S i) v0 hv0 (b i)
    have e : (univ.filter fun y : Cube V => b i = parity (S i) y) =
        univ.filter fun y : Cube V => parity (S i) y = b i := by
      ext y; simp [eq_comm]
    rw [e]
    have h' : ((univ.filter fun y : Cube V => parity (S i) y = b i).card : ℝ) * 2 =
        2 ^ Fintype.card V := by exact_mod_cast h
    linarith
  have hN : ∑ y : Cube V, (univ.filter fun i => b i = parity (S i) y).card =
      ∑ i, (univ.filter fun y : Cube V => b i = parity (S i) y).card := by
    simp only [card_filter]; rw [sum_comm]
  have hsum : ∑ y : Cube V, sat S b y = ∑ _y : Cube V, (Fintype.card I : ℝ) / 2 := by
    have e1 : ∑ y : Cube V, sat S b y =
        ((∑ y : Cube V, (univ.filter fun i => b i = parity (S i) y).card : ℕ) : ℝ) := by
      simp only [sat]; push_cast; rfl
    rw [e1, hN]; push_cast
    rw [sum_congr rfl fun i _ => hi i]
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
    push_cast; ring
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le univ_nonempty hsum.ge
  exact hy.trans (sat_le_opt S b y)

/-- A uniformly random assignment satisfies seven eighths of the clauses, so the optimum of
every clause set is at least `7/8` of its size. -/
lemma clauseOpt_ge (h3 : ∀ i, (S i).card = 3) (W : Finset (Pattern S)) :
    (7/8 : ℝ) * W.card ≤ clauseOpt S W := by
  have hq : ∀ q : Pattern S,
      ((univ.filter fun y : Cube V => restrict S y q.1 ≠ q.2).card : ℝ) =
        7/8 * 2 ^ Fintype.card V := by
    intro q
    have h := fiber_card S q.1 (h3 q.1) q.2
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Cube V)))
      (fun y => restrict S y q.1 = q.2)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at hc
    have h' : ((univ.filter fun y : Cube V => restrict S y q.1 = q.2).card : ℝ) * 8 =
        2 ^ Fintype.card V := by exact_mod_cast h
    have hc' : ((univ.filter fun y : Cube V => restrict S y q.1 = q.2).card : ℝ) +
        ((univ.filter fun y : Cube V => ¬ restrict S y q.1 = q.2).card : ℝ) =
        2 ^ Fintype.card V := by exact_mod_cast hc
    linarith
  have hN : ∑ y : Cube V, (W.filter fun q => restrict S y q.1 ≠ q.2).card =
      ∑ q ∈ W, (univ.filter fun y : Cube V => restrict S y q.1 ≠ q.2).card := by
    simp only [card_filter]; rw [sum_comm]
  have hsum : ∑ y : Cube V, clauses S W y = ∑ _y : Cube V, (7/8 : ℝ) * W.card := by
    have e1 : ∑ y : Cube V, clauses S W y =
        ((∑ y : Cube V, (W.filter fun q => restrict S y q.1 ≠ q.2).card : ℕ) : ℝ) := by
      simp only [clauses]; push_cast; rfl
    rw [e1, hN]; push_cast
    rw [sum_congr rfl fun q _ => hq q]
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
    push_cast; ring
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le univ_nonempty hsum.ge
  exact hy.trans (clauses_le_opt S W y)
end Optima

/-- **Factor two for Max-3-XOR.** One linear formulation with one inequality per local
assignment and one per equation certifies `2 OPT` for every right-hand side. -/
theorem xor_factor_two (S : I → Finset V) (hne : ∀ i, (S i).Nonempty) :
    fcLP 1 (sat S) (fun b => 2 * opt S b) (opt S) ≤
      Fintype.card (Pattern S) + Fintype.card I := by
  have h := Proof.fcLP_le_card (τ := (1:ℝ)) one_ne_zero (val := sat S)
    (C := fun b => 2 * opt S b) (Sd := opt S) (L := ⊤) (s := ineq S) (p := point S)
    (w := fun b => (wlin S (xorCoeff S b)).toAffineMap)
    ⟨fun y => point_mem S y, fun b _ => ⟨fun y => xor_point S b y,
      fun x hx => by
        simp only [one_mul, LinearMap.coe_toAffineMap]
        have := opt_ge_half hne b
        linarith [xor_le S hx b]⟩⟩
  simpa [Fintype.card_sum] using h

/-- **Factor 8/7 for Max-3-SAT.** The same formulation certifies `(8/7) OPT` for every set of
clauses on the scopes. -/
theorem sat_factor_eight_sevenths (S : I → Finset V) (h3 : ∀ i, (S i).card = 3) :
    fcLP 1 (clauses S) (fun W => 8/7 * clauseOpt S W) (clauseOpt S) ≤
      Fintype.card (Pattern S) + Fintype.card I := by
  have h := Proof.fcLP_le_card (τ := (1:ℝ)) one_ne_zero (val := clauses S)
    (C := fun W => 8/7 * clauseOpt S W) (Sd := clauseOpt S) (L := ⊤) (s := ineq S)
    (p := point S) (w := fun W => (wlin S (satCoeff S W)).toAffineMap)
    ⟨fun y => point_mem S y, fun W _ =>
      ⟨fun y => sat_point S W y, fun x hx => by
        simp only [one_mul, LinearMap.coe_toAffineMap]
        have := clauseOpt_ge h3 W
        linarith [sat_le S hx W]⟩⟩
  simpa [Fintype.card_sum] using h

end CSP
