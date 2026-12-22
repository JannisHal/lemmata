module

public import Lemmata.TspBounds.Weighted.Signs

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The two slots of a pair transmit the row test unless their key
is hit. A chain variable does the same between consecutive blocks,
and the first chain variable has just one slot. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

lemma pair_slots (b : Block l n) (a : Bool) :
    (univ.filter fun s => control s = .inr (b,a)) = {(b,a,1),(b,a,2)} := by
  ext ⟨b',a',j⟩
  rw [mem_filter]
  fin_cases j <;> simp [control]

lemma initial_slot (v : Name n) (j : Fin l) (hj : j.val = 0) :
    (univ.filter fun s => control s = .inl (v,j.castSucc)) = {((v,j),false,0)} := by
  ext ⟨⟨u,i⟩,a,k⟩
  rw [mem_filter]
  cases a <;> fin_cases k <;> simp [control,root]; grind

lemma next_slots (v : Name n) (i j : Fin l) (h : j.val = i.val+1) :
    (univ.filter fun s => control s = .inl (v,j.castSucc)) =
      {((v,i),true,0),((v,j),false,0)} := by
  ext ⟨⟨u,k⟩,a,d⟩
  rw [mem_filter]
  cases a <;> fin_cases d <;> simp [control,root]; grind

variable {A : Finset (Switch l n)} {S : Finset (Row l n)} {w : Wiring l n}

lemma EqualSigns.transmit (h : EqualSigns w A S) {k : Key l n} (hk : k ∉ affected A)
    {x y : Slot l n} (he : (univ.filter fun s => control s = k) = {x,y}) (hn : x ≠ y) :
    site w x ∈ S ↔ site w y ∈ S := by
  have ht := h.product k hk
  rw [he,prod_insert (by simpa using hn),prod_singleton] at ht
  by_cases hx : site w x ∈ S <;> by_cases hy : site w y ∈ S <;>
    simp [slotSign,hx,hy] at ht ⊢ <;> norm_num at ht

lemma EqualSigns.pair (h : EqualSigns w A S) (b : Block l n) (a : Bool)
    (hk : Sum.inr (b,a) ∉ affected A) :
    site w (b,a,1) ∈ S ↔ site w (b,a,2) ∈ S :=
  h.transmit hk (pair_slots b a) (by simp)

lemma EqualSigns.initial (h : EqualSigns w A S) (v : Name n) (j : Fin l) (hj : j.val = 0)
    (hk : Sum.inl (v,j.castSucc) ∉ affected A) : site w ((v,j),false,0) ∉ S := by
  have ht := h.product _ hk
  rw [initial_slot v j hj,prod_singleton] at ht
  intro he
  norm_num [slotSign,he] at ht

lemma EqualSigns.next (h : EqualSigns w A S) (v : Name n) (i j : Fin l)
    (hj : j.val = i.val+1) (hk : Sum.inl (v,j.castSucc) ∉ affected A) :
    site w ((v,i),true,0) ∈ S ↔ site w ((v,j),false,0) ∈ S :=
  h.transmit hk (next_slots v i j hj) (by simp)

end TspWeighted
