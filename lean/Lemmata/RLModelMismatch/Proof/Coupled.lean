module

public import Lemmata.RLModelMismatch.Proof.Responses
public import Lemmata.RLModelMismatch.Proof.SampledSarsa
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.SarsaExample

/-- The nonstationary policy takes the free action once, then always pays one.
The equation using the same initial-policy value for the next state is false. -/
theorem reset_counterexample : (
    let C := exactModel (1/2) (by norm_num) (by norm_num)
    ∀ τ : Bool → C.Kernel,
      (let V := C.game (fun _ => true) Prod.snd τ
       V ((),false) = 1 ∧ V ((),true) = 2 ∧ V ((),false) ≠ 0 + (1/2) * V ((),false))) := by
  intro C τ V
  have he (z : Bool) : V ((),z) = (if z then 1 else 0) + 1/2 * V ((),true) := by
    have hp : (τ z ((),z)).val () = 1 := by simpa using (C.kernel_prob (τ z) ((),z)).2
    have h := C.game_recursion (fun _ => true) Prod.snd τ ((),z)
    simpa [V, rowDot, advance, hp, model] using h
  have hf := he false
  have ht := he true
  norm_num at hf ht
  exact ⟨by linarith, by linarith, by linarith⟩

end Lemmata.RLModelMismatch.SarsaExample

namespace Lemmata.RLModelMismatch.Coupled
noncomputable section

/-- From state zero split evenly between one and two. A single bit in the
transition matrix assigns one of them to the bad absorbing state four, and
the other to the free absorbing state three. -/
def dest (z : Bool) (s : Fin 5) : Fin 5 :=
  if s = 1 then (if z then 4 else 3) else if s = 2 then (if z then 3 else 4) else s

def point (s : Fin 5) : StateValues (Fin 5) := fun j => if s = j then 1 else 0

def row (z : Bool) (s : Fin 5) : StateValues (Fin 5) :=
  if s = 0 then fun j => (point 1 j + point 2 j) / 2 else point (dest z s)

lemma row_dot (z : Bool) (s : Fin 5) (v : StateValues (Fin 5)) :
    rowDot (row z s) v = if s = 0 then (v 1 + v 2) / 2 else v (dest z s) := by
  by_cases hs : s = 0
  · simp [row, hs, rowDot, div_mul_eq_mul_div, ← Finset.sum_div, add_mul,
      Finset.sum_add_distrib, point]
  · simp [row, hs, rowDot, point]

lemma row_prob (z : Bool) (s : Fin 5) : IsProbabilityRow (row z s) := by
  constructor
  · intro j
    have hp (i) : 0 ≤ point i j := by unfold point; split <;> norm_num
    unfold row
    split
    · exact div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)
    · exact hp _
  · simpa [rowDot] using row_dot z s (fun _ => 1)

def model : Simulator (Fin 5) Unit where
  discount := 1/2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => if i.1 = 4 then 1 else 0
  nominal := fun i => row false i.1
  nominal_prob := fun i => row_prob _ _

def offsets (i : Fin 5 × Unit) : RowSet (Fin 5) where
  carrier := Set.range fun z => row z i.1 - model.nominal i
  nonempty := Set.range_nonempty _
  compact := (Set.finite_range _).isCompact

/-- The rectangular hull of the two allowed matrices. -/
def hull : Uncertainty model where
  trueOffsets := offsets
  proxyOffsets := offsets
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    rintro i _ ⟨z,rfl⟩
    rw [add_sub_cancel]
    exact row_prob _ _

/-- Each row set is exactly the projection of the two-matrix uncertainty set. -/
theorem projected_rows (i : Fin 5 × Unit) :
    ((hull.trueOffsets i).translate (model.nominal i)).carrier = Set.range (fun z => row z i.1) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z, (add_sub_cancel ..).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_, ⟨z,rfl⟩, add_sub_cancel ..⟩

def matrix (z : Bool) : hull.Kernel := fun i =>
  ⟨row z i.1, by rw [projected_rows]; exact ⟨z,rfl⟩⟩

def clock (h : Fin 5 × ℕ) := h.2 + 1

def costToGo (z : Bool) (s : Fin 5) : ℝ :=
  if s = 0 then 1/4 else if s = 4 then 2 else if dest z s = 4 then 1 else 0

/-- With the matrix chosen as a whole at each time, every sequence of the two
matrices gives the same expected discounted cost from the initial state. -/
theorem coupled_cost (z : ℕ → Bool) :
    hull.game clock (fun _ => ()) (matrix ∘ z) (0,0) = 1/4 := by
  let v := fun h : Fin 5 × ℕ => costToGo (z h.2) h.1
  have hb (h) : |v h| ≤ 2 := by
    unfold v costToGo
    split_ifs <;> norm_num
  have he (h : Fin 5 × ℕ) : model.cost (h.1, ()) + model.discount *
      rowDot ((matrix ∘ z) h.2 (h.1, ())).val (v ∘ advance clock h) = v h := by
    obtain ⟨s,n⟩ := h
    change (if s = 4 then (1:ℝ) else 0) + 1/2 * rowDot (row (z n) s)
      (fun j => costToGo (z (n+1)) j) = costToGo (z n) s
    rw [row_dot]
    fin_cases s <;> cases hn : z n <;> cases hm : z (n+1) <;> norm_num [costToGo, dest]
  have hc := hull.game_comparison clock (fun _ => ()) (matrix ∘ z) v hb
  rw [le_antisymm (hc.1 (fun h => (he h).le)) (hc.2 (fun h => (he h).ge))]
  rfl

def value (s : Fin 5) : ℝ :=
  if s = 0 then 1/2 else if s = 4 then 2 else if s = 3 then 0 else 1

private lemma hull_value : hull.policyValue (fun _ => ()) = value := by
  symm
  apply (hull.true_policy_contracting (fun _ => ())).fixedPoint_unique
  funext s
  let i := (s, ())
  change model.bellmanRows hull.trueOffsets value i = value s
  apply le_antisymm
  · obtain ⟨P,hP⟩ := hull.worst_rows value
    rw [hP]
    have hp := (projected_rows i).subset (P i).property
    obtain ⟨z, hz⟩ := hp
    rw [← hz, row_dot]
    dsimp [i]
    fin_cases s <;> cases z <;> norm_num [model, dest, value]
  · apply le_trans _ (hull.kernel_le value (matrix (decide (s = 1))) i)
    change value s ≤ (if s = 4 then (1:ℝ) else 0) + 1/2 * rowDot (row (decide (s = 1)) s) value
    rw [row_dot]
    fin_cases s <;> norm_num [dest, value]

/-- Row-wise maximization gives the wrong cost for the coupled model. This
separates Bellman evaluation, not the two game orders in a one-action model. -/
theorem rectangular_gap :
    greedyValues hull.robustQ 0 = 1/2 ∧
    ∀ z : ℕ → Bool, hull.game clock (fun _ => ()) (matrix ∘ z) (0,0) =
      greedyValues hull.robustQ 0 - 1/4 := by
  obtain ⟨π,hπ⟩ := exists_greedy hull.robustQ
  have he : π = fun _ => () := by funext; exact Subsingleton.elim _ _
  rw [← hull.greedy_policy_value hull.robustQ_fixed hπ, he, hull_value]
  norm_num [coupled_cost, value]

end
end Lemmata.RLModelMismatch.Coupled
