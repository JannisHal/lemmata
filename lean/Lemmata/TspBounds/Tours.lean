module

public import Lemmata.TspBounds.Statement
public import Lemmata.BoundedIndependence.FixedHost.Graphic.Assembly

/-!
# From a circuit to a visit order and back

The choice of orientation, starting point and listing is made without seeing
any distances. This matters when all objectives must use the same points.
-/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence FixedHost FixedHost.Rank.Graphic
open Finset Equiv.Perm

variable {N : ℕ}

/-- Conjugate the cyclic shift on positions by the listing of the cities. -/
def successor (π : Equiv.Perm (Fin N)) := π * finRotate N * π⁻¹

/-- Both directions of each undirected edge count once in the circuit matrix. -/
def Represents (C : Circuit (Fin N)) (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ i j, C.w i j = steps (successor π) i j

private lemma single (hN : 3 ≤ N) (π : Equiv.Perm (Fin N)) : Single (successor π) := by
  have h : 2 ≤ N := by omega
  have hc : (successor π).IsCycle := (isCycle_finRotate_of_le h).conj
  have hm (i : Fin N) : successor π i ≠ i := by
    have he := (mem_support (f := finRotate N) (x := π.symm i)).mp
      (by rw [support_finRotate_of_le h]; exact mem_univ _)
    intro hi
    apply he
    apply π.injective
    rw [π.apply_symm_apply]
    exact hi
  intro S hs stable
  obtain ⟨x,hx⟩ := hs
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i,rfl⟩ := hc.exists_pow_eq (hm x) (hm y)
  clear hm hc
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_apply, stable]; exact ih

theorem order_circuit (hN : 3 ≤ N) (π : Equiv.Perm (Fin N)) :
    ∃ C : Circuit (Fin N), Represents C π :=
  ⟨circuit (single hN π) (by rwa [Fintype.card_fin]), fun _ _ => rfl⟩

private def cover (C : Circuit (Fin N)) : Factor (⊤ : SimpleGraph (Fin N)) where
  nb i := univ.filter (fun j => C.w i j = 1)
  two i := by
    have e (j) : C.w i j = if C.w i j = 1 then 1 else 0 := by
      have := C.binary i j
      split <;> omega
    simpa using (show (∑ j, if C.w i j = 1 then 1 else 0) = 2 by
      exact (sum_congr rfl fun j _ => (e j).symm).trans (C.full i))
  symm := by intro i j; simp [C.symm i j]
  sub := by
    intro i j hj
    exact (SimpleGraph.top_adj _ _).mpr fun e => by subst j; simp [C.zero] at hj

/-- A Hall orientation of the degree-two graph is a single cycle: a smaller
orbit would be closed under both neighbors, contradicting a subtour cut. -/
theorem circuit_order (hN : 3 ≤ N) (C : Circuit (Fin N)) :
    ∃ π : Equiv.Perm (Fin N), Represents C π := by
  let F := cover C
  obtain ⟨p,hp,hne⟩ := F.orient
  have adj (i j) : j ∈ F.nb i ↔ C.w i j = 1 := by simp [F,cover]
  have next (i) : C.w i (p i) = 1 := (adj _ _).mp (hp i)
  have prev (i) : p.symm i ∈ F.nb i := F.symm (by simpa using hp (p.symm i))
  have two {i j} (hj : C.w i j = 1) : j = p i ∨ j = p.symm i :=
    F.cases_two (hp i) (prev i) (hne i) ((adj _ _).mpr hj)
  have move (i) : p i ≠ i := by
    intro e
    have := next i
    rw [e,C.zero] at this
    contradiction
  let x : Fin N := ⟨0, by omega⟩
  have cyc : p.IsCycle := by
    refine ⟨x,move x,fun y _ => ?_⟩
    by_contra hy
    apply C.no_closed (p.SameCycle x) ⟨x,SameCycle.refl p x⟩ ⟨y,hy⟩ (fun i _ => C.full i)
    intro i hi j hj
    rcases two (Nat.le_antisymm (C.binary i j) hj) with rfl|rfl <;> simpa using hi
  have hs : p.support = univ := eq_univ_of_forall fun i => mem_support.mpr (move i)
  have h : 2 ≤ N := by omega
  obtain ⟨π,hπ⟩ := isConj_iff.mp ((isCycle_finRotate_of_le h).isConj cyc
    (by rw [support_finRotate_of_le h,hs]))
  refine ⟨π, fun i j => ?_⟩
  rw [successor,hπ,steps,arc,arc]
  by_cases a : p i = j
  · subst j
    have b : p (p i) ≠ i := fun e => hne i (p.eq_symm_apply.mpr e)
    simp [next,b]
  by_cases b : p j = i
  · rw [C.symm i j, ite_eq_right a, ite_eq_left b, zero_add]
    simpa only [b] using next j
  have e : C.w i j ≠ 1 := fun e => (two e).elim (fun ha => a ha.symm)
    (fun hb => b (p.eq_symm_apply.mp hb))
  have := C.binary i j
  simp [a,b]
  omega

/-- The factor of two is just the two orientations of each edge. -/
theorem Represents.price {C : Circuit (Fin N)} {π : Equiv.Perm (Fin N)}
    (h : Represents C π) (D : Fin N → Fin N → ℝ) (hs : ∀ i j, D i j = D j i) :
    twice D C = 2 * cost D π := by
  let p := successor π
  have rev : (∑ i, ∑ j, D i j * (arc p j i : ℝ)) = ∑ i, ∑ j, D i j * (arc p i j : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
  have fwd : (∑ i, ∑ j, D i j * (arc p i j : ℝ)) = cost D π := by
    have hr (i) : p (π i) = π (finRotate N i) := by simp [p,successor]
    simp only [arc,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,
      sum_ite_eq,mem_univ,ite_true]
    rw [← Equiv.sum_comp π (fun i => D i (p i))]
    simp only [hr,cost]
  unfold twice
  unfold Represents at h
  simp only [h, steps, Nat.cast_add, mul_add, sum_add_distrib]
  exact (congrArg₂ (· + ·) fwd (rev.trans fwd)).trans (two_mul _).symm

end Lemmata.TspBounds
