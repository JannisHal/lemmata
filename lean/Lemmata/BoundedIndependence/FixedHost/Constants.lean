module

public import Lemmata.BoundedIndependence.FixedHost.Accounting
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
namespace FixedHost

/-- Exact, rational-power certificate for g(1373/10000) < 0 at a=33/200.
    The two sides have over two million bits. -/
theorem entropy_certificate :
    (4614319:ℕ)^30000 * 200^(21*1373) * 1373^(14*1373) * 8627^(14*8627)
    < 1600000^30000 * 33^(21*1373) * 10000^140000 * 2^40000 := by
  decide +kernel

/-- Exact check of f(a)=4614319/1600000 for that rational a. -/
theorem binomial_certificate :
    (200^3 + 7*33*200^2 + 21*33^2*200 + 35*33^3 : ℕ) * 1600000 =
      4614319 * 200^3 := by decide +kernel

/-- The gap survives 184 extra cities. All denominators have been cleared. -/
theorem factor_slack (n N r : ℕ) (hn : 2000 ≤ n) (hN : N ≤ 185*n + 184)
    (hd : 1373*(7*n) ≤ 10000*(3*r)) :
    100173*(50000*N+7*n) ≤ 100000*(50000*(N+r)) := by omega

theorem decoded_slack {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]
    {A : Host V J} {b : J → Bool} {r : ℕ} (T : Ledger A b r)
    (n N : ℕ) (hn : 2000 ≤ n) (hN : N ≤ 185*n + 184)
    (hd : ∀ y, 1373*(7*n) ≤ 10000*A.loss b y) :
    100173*(50000*N+7*n) ≤ 100000*(50000*(N+r)) := by
  obtain ⟨y,hy⟩ := T.decode
  exact factor_slack n N r hn hN (le_trans (hd y) (Nat.mul_le_mul_left 10000 hy))

end FixedHost
