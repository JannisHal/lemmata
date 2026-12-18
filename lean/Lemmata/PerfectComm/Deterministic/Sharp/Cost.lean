module

public import Lemmata.PerfectComm.Deterministic.Sharp.Merger

@[expose] public section

/-! Exact summation of the communication charged by the merge.
The additive correction makes the two recursive calls telescope. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j d : ℕ} {a b : ℝ}
namespace Level
variable {J L : ℕ}

def tailCost (J i : ℕ) := (28800*(J+i+1)+13800)*J^2

theorem cost_eq (J i : ℕ) :
    cost J i + tailCost J i =
      2^i*(16777216*J + 148860*J^2 + 28800*J^3 + 61920*i*J^2) := by
  induction i with
  | zero =>
    simp only [cost,Seed.cost,Seed.rounds,tailCost,e,base,width]
    ring
  | succ i ih =>
    rw [cost,price]
    unfold tailCost e block r width at *
    rw [pow_succ 2 i]
    linarith only [ih]

theorem cost_le (big : 28 ≤ J) (le : i ≤ J) :
    cost J i ≤ 2^i*(120000*J^3) := by
  apply (Nat.le_add_right _ (tailCost J i)).trans
  rw [cost_eq]
  apply Nat.mul_le_mul_left
  have sq : 784 ≤ J^2 := by simpa using Nat.pow_le_pow_left big 2
  have c := Nat.mul_le_mul_right J sq
  have b := Nat.mul_le_mul_right (J^2) big
  have a := Nat.mul_le_mul_right (J^2) le
  linarith only [a,b,c,show 0 ≤ J^3 by omega]

theorem fits_max (L : ℕ) (p : 0 < J) : L ≤ J*2^digits L :=
  (below L).le.trans (Nat.le_mul_of_pos_left _ p)

def depth (L : ℕ) := Nat.find
  (show ∃ r : ℕ, L ≤ digits L * 2^r from ⟨_,fits_max L (digits_pos L)⟩)

theorem depth_le (L : ℕ) : depth L ≤ digits L :=
  Nat.find_min' _ (fits_max L (digits_pos L))

theorem limits (big : 28 ≤ digits L) :
    let d := depth L
    let J := digits L
    L ≤ block J d ∧ block J d ≤ 2*L ∧ d+4 ≤ J := by
  let J := digits L
  let d := depth L
  have q : ∀ i, L ≤ J*2^i → d ≤ i := fun _ h => Nat.find_min' _ h
  have full : L ≤ J*2^d :=
    Nat.find_spec (show ∃ r : ℕ, L ≤ digits L*2^r from ⟨_,fits_max L (digits_pos L)⟩)
  have size : 28 ≤ J := big
  have cap : L ≤ J*2^(J-4) := by
    have pos := (below L).le
    change L ≤ 2^J at pos
    apply pos.trans
    have eq : (2:ℕ)^J = 2^4 * 2^(J-4) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [eq]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨full,?_,show d+4 ≤ J by have := q _ cap; omega⟩
  change J*2^d ≤ 2*L
  by_cases z : d = 0
  · have l : J ≤ L+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
    rw [z,pow_zero]; omega
  · have prior := Nat.find_min (show ∃ r : ℕ, L ≤ digits L*2^r from
      ⟨_,fits_max L (digits_pos L)⟩) (show d-1 < d by omega)
    have eq : (2:ℕ)^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [eq,← Nat.mul_assoc]
    change ¬ L ≤ J * 2^(d-1) at prior
    omega

theorem bits_total (big : 28 ≤ digits L) :
    let J := digits L
    cost J (depth L) + (width J * L + 2*width J * L) ≤ 241000 * (L*J^2) := by
  let J := digits L
  obtain ⟨_,cap,le⟩ := limits big
  have d := cost_le big (show depth L ≤ digits L by omega)
  have top := Nat.mul_le_mul_right (120000*(digits L)^2) cap
  unfold block at top
  have use : digits L ≤ (digits L)^2 :=
    by have u := digits_pos L; nlinarith
  have last := Nat.mul_le_mul_left L use
  dsimp only [width,J]
  linarith only [d,top,last,show 0 ≤ L*digits L^2 by omega]

end Level
end Lemmata.PerfectComm.StabGen.Sharp
