module

public import Lemmata.TspBounds.Weighted.Wires

@[expose] public section

namespace Lemmata.TspBounds

/-! Half-edge counting for the chain. Each boundary link contributes
to different copies, and every internal link to adjacent hubs. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ}

def upper (m : Wire k n → ℕ) (b : Bool) (v : Name n) : Fin (k+2) → ℕ :=
  Fin.cases (m (loose k v false))
    (Fin.lastCases (m (loose k v true)) (fun j => m (mid b v j)))

lemma upper_first (m : Wire k n → ℕ) (b v) :
    upper m b v 0 = m (loose k v false) := by simp [upper]

lemma upper_last (m : Wire k n → ℕ) (b v) :
    upper m b v (Fin.last (k+1)) = m (loose k v true) := by
  rw [← Fin.succ_last]; simp only [upper,Fin.cases_succ,Fin.lastCases_last]

lemma upper_internal (m : Wire k n → ℕ) (b v) (j : Fin k) :
    upper m b v j.castSucc.succ = m (mid b v j) := by simp [upper]

def along (m : Wire k n → ℕ) (b : Bool) (v : Name n) (f : City (k+1) n → ℕ) :=
  ∑ j : Fin k, m (mid b v j) * (f (H b (v,j.castSucc) 5) + f (H b (v,j.succ) 0))

def terminals (m : Wire k n → ℕ) (b : Bool) (v : Name n) (f : City (k+1) n → ℕ) :=
  ∑ a, m (loose k v a) * f (rim k b v a)

def upTerm (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) (b : Bool) (p : Block (k+1) n) :=
  upper m b p.1 p.2.castSucc * f (H b p 0) + upper m b p.1 p.2.succ * f (H b p 5)

lemma chain_line (m : Wire k n → ℕ) (b v) (f : City (k+1) n → ℕ) :
    (∑ j, upTerm m f b (v,j)) = along m b v f + terminals m b v f := by
  unfold upTerm
  rw [sum_add_distrib,Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun j : Fin (k+1) =>
    upper m b v j.succ * f (H b (v,j) 5))]
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,Fin.succ_last,upper_first,upper_last,
    upper_internal,terminals,Fintype.sum_bool,rim,along,mul_add,sum_add_distrib]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  ac_rfl

def half {V E : Type} [Fintype E] (G : Road V E) (m : E → ℕ) (f : V → ℕ) :=
  ∑ e, m e * (f (G.src e) + f (G.dst e))

lemma half_join {V E A : Type} [Fintype E] [Fintype A] (G : Road V E) (D : Road V A)
    (m : E ⊕ A → ℕ) (f : V → ℕ) :
    half (G.join D) m f = half G (m ∘ Sum.inl) f + half D (m ∘ Sum.inr) f := by
  rw [half,Fintype.sum_sum_type]; rfl

lemma chain_test (m : Wire k n → ℕ) (f : City (k+1) n → ℕ) :
    half (middle k n) (m ∘ Sum.inl) f + half (ends k n) (fun e => m (.inr (.inl e))) f =
      ∑ b, ∑ p, upTerm m f b p := by
  have hm : half (middle k n) (m ∘ Sum.inl) f = ∑ b, ∑ v, along m b v f := by
    rw [half,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => by rw [Fintype.sum_prod_type]; rfl
  have ht : half (ends k n) (fun e => m (.inr (.inl e))) f = ∑ b, ∑ v, terminals m b v f := by
    rw [half,Fintype.sum_prod_type,Fintype.sum_bool]
    conv => rhs; rw [add_comm]
    simp only [ends,mul_add,sum_add_distrib]
    rfl
  rw [hm,ht,← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  conv => rhs; rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun v _ => (chain_line m b v f).symm

end TspWeighted
