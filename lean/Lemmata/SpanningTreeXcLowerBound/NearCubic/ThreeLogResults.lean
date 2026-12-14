module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.ThreeLogStatement
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.XC
public import Lemmata.SpanningTreeXcLowerBound.Sharp.Refinements
public import Lemmata.SpanningTreeXcLowerBound.Minor
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! The three-log bound for arbitrary real extensions, on every row size between `n/16` and
`n/8` after anchor deletions, and through clique minors. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.ExtendedFormulations Lemmata.SpanningTreeMinSplit Filter
open scoped Classical
noncomputable section

/-- The extension bound, also stated directly for every number of inequalities. -/
theorem three_log_xc : ThreeLogXc := fun _ hn hl =>
  ⟨ThreeLog.extension_bound hn hl, fun _ => ThreeLog.exact_bound hn hl⟩

private abbrev OffDiagonal (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private def zeroDiagonal (n : ℕ) : (OffDiagonal n → ℝ) →ₗ[ℝ] (Sym2 (Fin n) → ℝ) where
  toFun x e := if h : ¬e.IsDiag then x ⟨e,h⟩ else 0
  map_add' x y := by ext e; by_cases h : e.IsDiag <;> simp [h]
  map_smul' c x := by ext e; by_cases h : e.IsDiag <;> simp [h]

/-- Restoring zero diagonal coordinates is linear and costs no inequalities. -/
theorem three_log_matrix : ThreeLogMatrix := by
  intro n hn hl Eₙ r d q A b E h P t proj
  apply (three_log_xc n hn hl).2 r
  let eqL : (Fin d → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    LinearMap.pi (fun i => Fintype.linearCombination ℝ (E i))
  let L := ({h} : AffineSubspace ℝ (Fin q → ℝ)).comap eqL.toAffineMap
  let f := fun i => AffineMap.const ℝ (Fin d → ℝ) (b i) -
    (Fintype.linearCombination ℝ (A i)).toAffineMap
  let π := (Fintype.linearCombination ℝ P).toAffineMap + (AffineMap.const ℝ (Fin d → ℝ) t)
  have feas : polyhedron L f = {y | (∀ i, (∑ j, y j * A i j) ≤ b i) ∧
      (∀ i, (∑ j, y j * E i j) = h i)} := by
    ext y
    change (eqL y ∈ ({h}:AffineSubspace ℝ (Fin q → ℝ)) ∧
      ∀ i, 0 ≤ b i - (Fintype.linearCombination ℝ (A i)) y) ↔ _
    simp [eqL,funext_iff,Fintype.linearCombination_apply,sub_nonneg,and_comm]
  refine ⟨d,L,f,(zeroDiagonal n).toAffineMap.comp π,?_⟩
  have him : (π '' polyhedron L f) = convexHull ℝ ((fun (G : SimpleGraph (Fin n)) (e : Eₙ) =>
      if e.val ∈ G.edgeSet then (1:ℝ) else 0) '' {G | G.IsTree}) := by rw [feas]; exact proj
  change (fun x => zeroDiagonal n (π x)) '' polyhedron L f = _
  rw [← Set.image_image (zeroDiagonal n) π,him,LinearMap.image_convexHull,Set.image_image,
    spanningTreePolytope]
  congr 2
  funext G e
  by_cases hh : e.IsDiag
  · simp [zeroDiagonal,graphIncidence,hh,G.notMem_edgeSet_of_isDiag hh]
  · simp [zeroDiagonal,graphIncidence,hh]

/-- The bound holds for all sufficiently large `n`. -/
theorem three_log_asymptotic : ThreeLogAsymptotic := ThreeLog.exact_extensions

/-- The parameters of the proof work for every row size between `n/16` and `n/8`. -/
private theorem three_regime {n s : ℕ} (hn : 0 < n) (hl : 500000 ≤ Real.log (Real.log n))
    (lo : n ≤ 16*s) (hi : 8*s ≤ n) :
    ThreeLog.Regime n s (ThreeLog.countArms (ThreeLog.rootScale (Real.log n)))
      (ThreeLog.armLength (ThreeLog.rootScale (Real.log n))) (Real.log n)
      (ThreeLog.rootScale (Real.log n)) := by
  have c := ThreeLog.regime_at_log hn hl
  exact ⟨⟨⟨c.old.expL,c.old.big,c.old.klo,c.old.khi,lo,hi⟩,c.old.logBig⟩,
    c.ap,c.power,c.deep,c.number,c.length⟩

/-- Every row tight on one of the given trees is deleted; all tree columns remain. -/
theorem three_log_residual : ThreeLogResidual := fun _ _ hn hl lo hi _ hm A =>
  ThreeLog.anchor_lower (three_regime hn hl lo hi) hm A

/-- The rank bound on one layer, where the self-scaled bound is only quadratic. -/
theorem three_log_layer : ThreeLogLayer := by
  intro n s hn hl lo hi
  have c := three_regime hn hl lo hi
  have : NeZero (ThreeLog.countArms (ThreeLog.rootScale (Real.log n))) := ⟨c.kpos.ne'⟩
  have hh : 3*n ≤ 4*(Finset.univ : Finset (Fin n)).card := by simp; omega
  have hs : 2 ≤ s ∧ s < n := by have := c.old.fits; have := c.old.kpos; omega
  refine ⟨?_,single_layer_selfScaled_upper n s hs.1 hs.2⟩
  exact ThreeLog.rank_on_layouts (M := layerMatrix n s) c hh
    (fun S _ eq => ⟨⟨S,by rw [eq]; exact hs⟩,eq⟩) ThreeLog.Layout.tree (fun _ _ _ _ => rfl)

/-- The lower bound uses the order of the clique minor, with no change in constants. -/
theorem three_log_clique_minor : ThreeLogCliqueMinor := by
  intro V _ G t ht hl hG hM
  let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have h := graph_minor_xc hG SimpleGraph.connected_top hM
  rw [graphTreePolytope_top] at h
  exact (three_log_xc t ht hl).1.trans h

/-- The row/column branch sets of the crossbar and the subdivision model. -/
theorem three_log_sparse : ThreeLogSparse := by
  intro k hk hl
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact ⟨three_log_clique_minor hk hl ((crossbarModel k).connected SimpleGraph.connected_top)
           (crossbarModel k).hasMinor,
         three_log_clique_minor hk hl
           ((subdividedCliqueModel k).connected SimpleGraph.connected_top)
           (subdividedCliqueModel k).hasMinor⟩

/-- A square-root clique minor gives a bound of order `N √N / (log N)³`. -/
theorem three_log_sqrt_minor : ThreeLogSqrtMinor := by
  intro b hb
  refine ⟨⌈(Real.exp (Real.exp 500000) / b)^2⌉₊, ?_⟩
  intro V _ G t N hN hsize hG hM
  have hsq : (Real.exp (Real.exp 500000) / b)^2 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hge : Real.exp (Real.exp 500000) ≤ t :=
    ((div_le_iff₀ hb).mp (Real.le_sqrt_of_sq_le hsq)).trans ((mul_comm _ _).le.trans hsize)
  have ht : 0 < (t : ℝ) := (Real.exp_pos _).trans_le hge
  have ht' : 0 < t := by exact_mod_cast ht
  have hlt := (Real.le_log_iff_exp_le ht).2 hge
  have hl : 500000 ≤ Real.log (Real.log t) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlt)).2 hlt
  let : Nonempty (Fin t) := ⟨⟨0, ht'⟩⟩
  obtain ⟨M⟩ := hM.nonempty_spanningModel hG
  have hsurj : Function.Surjective M.vertexMap := by
    intro w
    obtain ⟨v⟩ := (M.fiber_connected w).nonempty
    exact ⟨v.val,v.property⟩
  have hle : t ≤ N := by simpa [N] using Nat.card_le_card_of_surjective M.vertexMap hsurj
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N by exact_mod_cast hle)
  have hpos : 0 < Real.log t := (Real.exp_pos _).trans_le hlt
  have hc : b^3 * N * Real.sqrt N ≤ (t:ℝ)^3 := calc
    _ = (b * Real.sqrt N)^3 := by
      rw [mul_pow, pow_succ (Real.sqrt N) 2, Real.sq_sqrt (Nat.cast_nonneg N), mul_assoc]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hsize _
  have hbnd : b^3 * N * Real.sqrt N / (10^430 * (Real.log N)^3) ≤
      (t : ℝ)^3 / (10^430 * (Real.log t)^3) := by
    exact div_le_div₀ (by positivity) hc (by positivity) (by gcongr)
  exact le_trans (ENat.natCast_le_natCast.mpr (Nat.add_le_add_right (Nat.floor_mono hbnd) 1))
    (three_log_clique_minor ht' hl hG hM)

end
end Lemmata.SpanningTreeXcLowerBound
