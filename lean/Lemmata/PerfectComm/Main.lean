module

public import Lemmata.PerfectComm.Bridge
public import Lemmata.PerfectComm.Comparison
public import Lemmata.PerfectComm.Multi.Bound
public import Lemmata.PerfectComm.Weighted.Bound
public import Lemmata.PerfectComm.Paper.CutMachine
public import Lemmata.PerfectComm.Paper.Forbidden
public import Lemmata.PerfectComm.Paper.Leaf.Result
public import Lemmata.PerfectComm.Paper.Rejection
public import Lemmata.PerfectComm.Paper.ThreeCycles
public import Lemmata.PerfectComm.Paper.Time.Public
public import Lemmata.PerfectComm.Paper.Time.Result

/-! Deterministic clique versus stable set on perfect graphs and on graphs omitting
an induced pattern. The two protocols share the same exact extension theorem. -/
@[expose] public section
namespace Lemmata.PerfectComm
open Lemmata.XCLowerBounds

/- Absorb the extra n inequalities and the rounding of the first logarithm. -/
private theorem size_power (A X n : ℕ) (hX : 0 < X) (hn : 2 ≤ n) :
    n + 2^(A * (Nat.log 2 n + 1) * X) ≤ n^((2*A+2)*X) := by
  have hl := Nat.log_pos (by decide : 1 < 2) hn
  have p : 2^(A * (Nat.log 2 n + 1) * X) ≤ n^(2*A*X) := by
    calc
      _ ≤ 2^(A * (2 * Nat.log 2 n) * X) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = (2^Nat.log 2 n)^(2*A*X) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  have pn : 0 < n := by omega
  calc
    _ ≤ n^(2*A*X+1) + n^(2*A*X+1) := Nat.add_le_add
      ((pow_one n).symm.le.trans (Nat.pow_le_pow_right pn (by omega)))
      (p.trans (Nat.pow_le_pow_right pn (by omega)))
    _ = n^(2*A*X+1) * 2 := (Nat.mul_two _).symm
    _ ≤ n^(2*A*X+1) * n := Nat.mul_le_mul_left _ hn
    _ = n^(2*A*X+2) := (pow_succ _ _).symm
    _ ≤ n^((2*A+2)*X) := Nat.pow_le_pow_right pn (by rw [Nat.add_mul]; omega)

-- DOCS_BEGIN_MAIN
/-- Disjointness leaves give an exact extension, not just a cover of positive entries. -/
theorem protocol_to_extension : ProtocolToExtension := by
  intro α _ _ G b pg protocol
  exact (extension_of_protocol pg protocol).xc_le

/-- On perfect graphs `C L J²` bits suffice, and `n^(C J²)` inequalities suffice for `n ≥ 2`. -/
theorem nearly_logarithmic : NearlyLogarithmic := by
  obtain ⟨A, run⟩ := Multi.communication_bound
  refine ⟨2*A+2, ?_⟩
  intro α _ _ G pg n L J
  have h : Can (game G) (A * L * J^2) := run pg
  have padded : Can (game G) ((2*A+2) * L * J^2) :=
    h.pad (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  refine ⟨padded, protocol_to_extension pg padded, ?_⟩
  intro hn
  apply (protocol_to_extension pg h).trans
  have pj : 0 < J := by unfold J; omega
  exact_mod_cast size_power A (J^2) n (by positivity) hn

/-- The prediction protocol also gives an explicit bound of `n + 2^(bits n)`. -/
theorem perfect_xc_bound : PerfectXcBound := by
  intro α _ _ G pg
  exact protocol_to_extension pg (perfect_communication pg)

/-- For every fixed `q`, eventually `xc(STAB(G))^q ≤ n^(floor(log₂ n))` uniformly in `G`. -/
theorem perfect_xc_saving : PerfectXcSaving := by
  intro q
  obtain ⟨N, hN⟩ := asymptotic_saving q
  refine ⟨N, ?_⟩
  intro α _ _ G pg large
  apply (pow_le_pow_left' (perfect_xc_bound pg) q).trans
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr (hN _ large).2
-- DOCS_END_MAIN

end Lemmata.PerfectComm
