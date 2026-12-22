module

public import Lemmata.TspBounds.Weighted.ChainLinks

@[expose] public section

namespace Lemmata.TspBounds

/-! At a row port the multiplicity is the sum of two different edge
multiplicities. At a hub-to-leaf link there is just one edge. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ}

def total (m : Wire k n → ℕ) (b : Bool) (p : Port (Row (k+1) n)) :=
  m (tri b p) + m (tri b (p.1,p.2-1))

def atSlot (w : Wiring (k+1) n) (m : Wire k n → ℕ) (b : Bool) (s : Slot (k+1) n) :=
  total m b (slots w s)

def rowTerm (w : Wiring (k+1) n) (m : Wire k n → ℕ) (f : City (k+1) n → ℕ)
    (b : Bool) (p : Block (k+1) n) :=
  ∑ a, ∑ c, atSlot w m b (p,a,c) * f (F b p a (arm c))

def downTerm (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) (b : Bool) (p : Block (k+1) n) :=
  ∑ a, m (branch b p a) * (f (H b p (if a then 3 else 2)) + f (F b p a 0))

def rotate (k n : ℕ) : Equiv.Perm (Port (Row (k+1) n)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1)

lemma at_rows (w : Wiring (k+1) n) (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) (b : Bool) :
    (∑ p : Port (Row (k+1) n), m (tri b p) *
      (f (contact w b p) + f (contact w b (p.1,p.2+1)))) =
    ∑ p, total m b p * f (contact w b p) := by
  simp only [total,mul_add,add_mul,sum_add_distrib]
  congr 1
  refine Fintype.sum_equiv (rotate k n) _ _ ?_
  intro p
  cases p; simp [rotate]

lemma row_test (w : Wiring (k+1) n) (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) :
    half (triangles w) (fun z => m (tri z.1 z.2)) f = ∑ b, ∑ p, rowTerm w m f b p := by
  rw [half,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => (at_rows w m f b).trans ?_
  rw [← Equiv.sum_comp (slots w),Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [rowTerm,atSlot,contact,Equiv.symm_apply_apply]
  rfl

lemma branch_test (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) :
    half (branches (k+1) n) (fun z => m (branch z.1 z.2.1 z.2.2)) f =
      ∑ b, ∑ p, downTerm m f b p := by
  rw [half,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type]; rfl

theorem wire_test (w : Wiring (k+1) n) (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) :
    half (wires w) m f =
      ∑ b, ∑ p, (upTerm m f b p + downTerm m f b p + rowTerm w m f b p) := by
  rw [wires,half_join,half_join,half_join]
  simp only [sum_add_distrib]
  rw [← chain_test,← branch_test,← row_test,add_assoc]
  ac_rfl

end TspWeighted
