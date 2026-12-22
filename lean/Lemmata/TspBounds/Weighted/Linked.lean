module

public import Lemmata.TspBounds.Weighted.Wires
public import Lemmata.TspBounds.Weighted.Connectivity

@[expose] public section

namespace Lemmata.TspBounds

/-! The physical graph is connected whenever the row-list incidence
condition holds. Every switch and every whole list is connected before
using the triangle edges. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k l n : ℕ}

def Coherent (f : City l n → Prop) := ∀ i r, f (i,r) ↔ f (i,0)

lemma coherent_of_arms {w : Wiring (k+1) n} {t : Twists (k+1) n} {q : Edge k n → ℕ}
    {f : City (k+1) n → Prop} (h : (physical w t).Stable q f)
    (arms : ∀ i, 0 < q (.inl (i,0)) ∧ 0 < q (.inl (i,1)) ∧ 0 < q (.inl (i,3)) ∧
      0 < q (.inl (i,4)) ∧ (0 < q (.inl (i,2)) ∨ 0 < q (.inl (i,5)))) :
    Coherent f := by
  intro i r
  let g (j : Fin 6) := f (i,flip (lift t i) j)
  have he (j) (hj : 0 < q (.inl (i,j))) : g j ↔ g (j+1) := h _ hj
  obtain ⟨h0,h1,h3,h4,h25⟩ := arms i
  have ha : g 0 ↔ g 1 := he _ h0
  have hb : g 1 ↔ g 2 := he _ h1
  have hc : g 3 ↔ g 4 := he _ h3
  have hd : g 4 ↔ g 5 := he _ h4
  have he' : g 2 ↔ g 3 := by
    rcases h25 with h2|h5
    · exact he _ h2
    have hu : g 5 ↔ g 0 := he _ h5
    exact (ha.trans hb).symm.trans ((hc.trans hd).trans hu).symm
  have hg (j) : g j ↔ g 0 := by fin_cases j <;> simp only [Fin.isValue] <;> tauto
  simpa [g] using (hg ((flip (lift t i)).symm r)).trans (hg ((flip (lift t i)).symm 0)).symm

def anchor (k : ℕ) (b : Bool) (v : Name n) := H b (v,(0:Fin (k+1))) 0

lemma link_list {w : Wiring (k+1) n} {t : Twists (k+1) n}
    {f : City (k+1) n → Prop} (h : (physical w t).Stable (fun _ => 1) f)
    (x : City (k+1) n) : f x ↔ f (anchor k false (name x.1)) := by
  have co := coherent_of_arms h (by simp)
  have hu (e) : f ((wires w).src e) ↔ f ((wires w).dst e) := h (.inr e) Nat.zero_lt_one
  have hc (b v) (j : Fin (k+1)) : f (H b (v,j) 0) ↔ f (anchor k b v) := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have he : f (H b (v,j.castSucc) 5) ↔ f (H b (v,j.succ) 0) := hu (mid b v j)
      exact he.symm.trans ((co _ _).trans ih)
  have ha (b) (p : Block (k+1) n) : f (H b p 0) ↔ f (anchor k false p.1) := by
    refine (hc b p.1 p.2).trans ?_
    cases b
    · rfl
    · exact (hu (loose k p.1 false)).symm
  have hl (b p a) : f (F b p a 0) ↔ f (H b p 0) :=
    (hu (branch b p a)).symm.trans (co _ _)
  obtain ⟨⟨b,p,j⟩,r⟩ := x
  refine (co _ _).trans (Iff.trans ?_ (ha b p))
  fin_cases j
  · rfl
  · exact hl b p false
  · exact hl b p true

theorem linked {w : Wiring (k+1) n} (hw : Connected w) (t : Twists (k+1) n) :
    (physical w t).Linked (fun _ => 1) := by
  intro f h x y
  let g (v : Name n) := f (anchor k false v)
  have he (r : Row (k+1) n) (c) : g (label w (r,c)) ↔ g (label w (r,c+1)) := by
    have ht : f (contact w false (r,c)) ↔ f (contact w false (r,c+1)) :=
      h (.inr (tri false (r,c))) Nat.zero_lt_one
    exact (link_list h _).symm.trans (ht.trans (link_list h _))
  refine (link_list h x).trans ((hw g ?_ _ _).trans (link_list h y).symm)
  intro r c d
  have ha : g (label w (r,0)) ↔ g (label w (r,1)) := he r 0
  have hb : g (label w (r,1)) ↔ g (label w (r,2)) := he r 1
  fin_cases c <;> fin_cases d <;> simp only <;> tauto

end TspWeighted
