module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Deficit
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read the four parity votes. Reversing the interpretation at the two
index-zero ports changes the sum by an even number. A single deficit
therefore forces an odd number of ones, leaving at most one dissent.
-/

def oddBit (n : ℕ) := decide (n%2 = 1)

lemma bit_toNat (n : ℕ) : (oddBit n).toNat = n%2 := by
  by_cases h : n%2 = 1 <;> simp [oddBit,h]
  omega

def votes (a b c d w : Bool) :=
  mismatch a (!w) + mismatch b w + (mismatch d (!w) + mismatch c w)

lemma best_vote : ∀ a b c d : Bool,
    ∃ w, votes a b c d w ≤ 2 ∧ ((a.toNat+b.toNat+c.toNat+d.toNat)%2 = 1 →
      votes a b c d w ≤ 1) := by
  decide +kernel

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] [Fintype E] {p : ℕ}
  (P : Plan J E X) (s : Side E → Bool) (C : Circuit (Town E p))

def readBit (x : Town E p) := oddBit ((P.extGraph s C).deg x)

def dissent (a : Side E) (mode k : Bool) :=
  mismatch (P.readBit s C (pin p a k)) (mode ^^ !k)

def loss4 (i : E) (mode : Bool) :=
  ∑ side, ∑ k, P.dissent s C (i,side) mode k

lemma formula (i : E) (mode : Bool) :
    let M := fun x => P.readBit s C (node p i x)
    P.loss4 s C i mode = votes (M 0) (M 2) (M 5) (M 7) mode := by
  simp [loss4,dissent,pin,index,votes,add_comm]

lemma majority (hp : 0 < p) (i : E) :
    ∃ w, P.loss4 s C i w ≤ P.deficit s C i := by
  let M := fun x => P.readBit s C (node p i x)
  by_cases h : P.deficit s C i = 0
  · rcases P.clean s C i hp h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
    · exact ⟨false,by rw [P.formula]; simp [votes,readBit,a,b,c,d,oddBit,mismatch]⟩
    · exact ⟨true,by rw [P.formula]; simp [votes,readBit,a,b,c,d,oddBit,mismatch]⟩
  obtain ⟨w,hw,he⟩ := best_vote (M 0) (M 2) (M 5) (M 7)
  refine ⟨w,?_⟩
  rw [P.formula]
  by_cases h1 : P.deficit s C i = 1
  · rw [h1]
    apply he
    simp only [M,readBit,bit_toNat]
    have := P.parity_deg s C i
    omega
  · exact hw.trans (by omega)

def rowLoss (w : Cube E) (a : Side E) := P.dissent s C a (w a.1) (!(s a))
def wireLoss (w : Cube E) (a : Side E) := P.dissent s C a (w a.1) (s a)

lemma split_loss (w : Cube E) :
    (∑ a, P.rowLoss s C w a) + (∑ a, P.wireLoss s C w a) =
      ∑ i, P.loss4 s C i (w i) := by
  rw [← sum_add_distrib,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro i _
  unfold loss4
  refine sum_congr rfl ?_
  intro b _
  simp only [rowLoss,wireLoss,Fintype.sum_bool]
  cases s (i,b) <;> simp [add_comm]

lemma sum_deficits :
    (∑ i, P.deficit s C i) ≤ ∑ x, (P.graph s C).loss x := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  exact Nat.le_add_right _ _

theorem read_all (hp : 0 < p) :
    ∃ w, (∑ a, P.rowLoss s C w a) + (∑ a, P.wireLoss s C w a) ≤
      ∑ x, (P.graph s C).loss x := by
  choose w hw using P.majority s C hp
  exact ⟨w,(P.split_loss s C w).le.trans
    ((sum_le_sum (fun i _ => hw i)).trans (P.sum_deficits s C))⟩

end Plan

end FixedHost.Rank.Paired
