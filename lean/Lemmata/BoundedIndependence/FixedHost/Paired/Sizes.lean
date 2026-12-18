module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Family
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Choose the last-coordinate size by rounding down. Padding costs at
most one block. The radius is still a fixed positive fraction of N.
-/
namespace Layered

def threshold (B M : ℕ) := 12000000*B*(12000000+M)+1
def fraction (B M : ℕ) : ℝ := ((4*12000000:ℝ)*B*M)⁻¹

lemma fraction_pos {B M : ℕ} (hB : 0 < B) (hM : 0 < M) :
    0 < fraction B M := by unfold fraction; positivity

theorem sizes {B M N : ℕ} (hB : 0 < B) (hM : 0 < M) (hN : threshold B M ≤ N) :
    ∃ n p d : ℕ, N = 12000000*(B*n)+p ∧ 0 < n ∧ 0 < p ∧ p ≤ B*n ∧
      M*d ≤ n ∧ fraction B M*N ≤ d := by
  let q := 12000000*B
  have hq : 0 < q := by unfold q; positivity
  let n := (N-1)/q
  let p := (N-1)%q+1
  let d := n/M
  have ht : q*(12000000+M) + 1 ≤ N := hN
  have hn : 12000000+M ≤ n := (Nat.le_div_iff_mul_le hq).mpr (by
    rw [mul_comm]; omega)
  have he : N = q*n+p := by
    have := Nat.div_add_mod (N-1) q
    unfold n p
    omega
  have hp : p ≤ q := Nat.mod_lt _ hq
  have hp' : p ≤ B*n := hp.trans (by
    unfold q; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
  have hd : M*d ≤ n := Nat.mul_div_le _ _
  have hn' : n ≤ 2*(M*d) := by
    have h1 : 1 ≤ d := (Nat.le_div_iff_mul_le hM).mpr (by omega)
    have h2 : M ≤ M*d := Nat.le_mul_of_pos_right _ h1
    have h3 := Nat.div_add_mod n M
    have h4 := Nat.mod_lt n hM
    unfold d at *
    omega
  refine ⟨n,p,d,?_,by omega,Nat.succ_pos _,hp',hd,?_⟩
  · rw [he,mul_assoc]
  have h : N ≤ 4*12000000*B*M*d := by
    calc
      N = q*n+p := he
      _ ≤ q*n+q*n := Nat.add_le_add_left (hp.trans (Nat.le_mul_of_pos_right _ (by omega))) _
      _ ≤ q*(2*(M*d))+q*(2*(M*d)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hn') (Nat.mul_le_mul_left _ hn')
      _ = _ := by unfold q; ring
  unfold fraction
  rw [inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h

end Layered

end FixedHost.Rank.Paired
