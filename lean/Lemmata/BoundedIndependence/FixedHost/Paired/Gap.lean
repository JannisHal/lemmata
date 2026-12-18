module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Supply
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Transfer a finite paired construction to labeled cities. The two
numeric premises are separate so they can be tuned without rebuilding
the graph or counting arguments.
-/

namespace Plan
variable {J E X V H : Type} [DecidableEq E] [Fintype E] [Fintype J] [Group H]
  (P : Plan J E X) {p g k N r : ℕ} {A : Alphabet H g} {α β γ : ℝ}

theorem gap {b : Cube J} {S : J → Finset V} (hp : 0 < p) (hN : 3 ≤ N)
    (hc : Fintype.card (Town E p) = N) (L : P.Lift A) (s : Cube J → Side E → Bool)
    (hs : ∀ x, P.Signals x (s x))
    (hr : ∀ a, ∃ U : Finset J, U.card ≤ k ∧ Local.Reads U (fun x => s x a))
    (hy : ∀ y, ∃ w, P.RealizesInput (evaluate S y) w)
    (hb : ∀ w, r < P.G.score P.O b w)
    (ha : 1 ≤ α) (ht : 1 ≤ β)
    (hno : 2*N*α*β ≤ (2*N+r : ℝ))
    (hyes : ∀ n : ℕ, g*n ≤ 2*Fintype.card E + g*(2*P.O.heads.card) →
      2*(N+n+p:ℝ) ≤ 2*N*γ) :
    ∃ D : Cube J → Pricing (Fin N), (∀ x, Bounded 4 (D x)) ∧
      Local.TourGap D (translate S b) (evaluate S) (2*k) α β γ := by
  let e := Fintype.equivFinOfCardEq hc
  let D := fun x => P.price p (s x)
  refine ⟨fun x => (D x).pull e.symm,fun x => (P.degree_four (s x) p).pull _,
    by omega,ha,ht,fun u v => P.locality p s hr (e.symm u) (e.symm v),?_,?_⟩
  · intro x C
    obtain ⟨w,hw⟩ := hy x
    have hh := P.costly_input hp (hs _) hw hb (C.pull e)
    rw [Circuit.pull_cost,hc] at hh
    exact hno.trans (by exact_mod_cast hh.le)
  · intro y
    obtain ⟨w,hw⟩ := hy y
    obtain ⟨C,n,hn,h⟩ := P.cheap_input hp (hc.symm ▸ hN) L (hs _) hw
    refine ⟨C.pull e.symm,?_⟩
    rw [Circuit.pull_cost]
    have he : ((D (evaluate S y)).pull e.symm).pull e.symm.symm = D (evaluate S y) := by
      unfold Pricing.pull
      simp
    rw [he]
    rw [hc] at h
    exact le_trans (by exact_mod_cast h) (hyes n hn)

end Plan

/-! The numerical budget for one million layers and girth parameter
100000. The variable u counts the number of copies in a layer. -/

abbrev α₄ : ℝ := 10088/10000
abbrev β₄ : ℝ := 1000008/1000000
abbrev γ₄ : ℝ := 1000004/1000000

lemma lower_prices {N u p : ℕ} (hN : N = 12000000*u+p) (hp : p ≤ u)
    {α : ℝ} (ha : α ≤ α₄) : 2*N*α*β₄ ≤ (2*N+↑(2119*(100*u)):ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (2:ℝ)*N))
    (by norm_num [β₄])) ?_
  rw [hN]
  unfold α₄ β₄
  push_cast
  linarith [show (p:ℝ) ≤ u by exact_mod_cast hp, Nat.cast_nonneg (α := ℝ) u]

lemma upper_prices {N u p n a : ℕ} (hN : N = 12000000*u+p) (hp : p ≤ u)
    (ha : a ≤ 3*u) (hn : 100000*n ≤ 2*(1500000*u) + 100000*(2*a)) :
    2*(N+n+p:ℝ) ≤ 2*N*γ₄ := by
  have hh : 1000000*(N+n+p) ≤ 1000004*N := by omega
  unfold γ₄
  rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
  have he : (1000000:ℝ)*(N+n+p) ≤ 1000004*N := by exact_mod_cast hh
  linarith

end FixedHost.Rank.Paired
