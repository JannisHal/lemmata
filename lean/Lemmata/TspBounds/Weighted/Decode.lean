module

public import Lemmata.TspBounds.Weighted.Pins
public import Lemmata.TspBounds.Weighted.Volume

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Decode the ports of any expanded tour. Both copies use the same
twist string, but their descriptions need not agree. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
open FixedHost.Rank (Cube)
variable {k n : ℕ}

def readRow (m : Wire k n → ℕ) (b : Bool) (c : Color) : Word (k+1) n :=
  fun r => odd (total m b (r,c))

def readUp (m : Wire k n → ℕ) (b : Bool) : Cube (Root (k+1) n) :=
  fun z => odd (upper m b z.1 z.2)
def readDown (m : Wire k n → ℕ) (b : Bool) : Cube (Leaf (k+1) n) :=
  fun z => odd (m (branch b z.1 z.2))

lemma row_xor (m : Wire k n → ℕ) (b : Bool) (r : Row (k+1) n) :
    (readRow m b 0 r ^^ readRow m b 1 r) = readRow m b 2 r := by
  let v (c) := odd (m (tri b (r,c)))
  simp only [readRow,total,odd_add]
  change ((v 0 ^^ v 2) ^^ (v 1 ^^ v 0)) = (v 2 ^^ v 1)
  cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl

lemma row_decode (m : Wire k n → ℕ) (b : Bool) (c : Color) :
    evenRow (readRow m b 0) (readRow m b 1) c = readRow m b c := by
  fin_cases c
  · rfl
  · rfl
  · exact funext (row_xor m b)

def decoded (w : Wiring (k+1) n) (m : Wire k n → ℕ) (b : Bool) :=
  readings w (readRow m b 0) (readRow m b 1) (readUp m b) (readDown m b)

lemma decode_leaf (w : Wiring (k+1) n) (m : Wire k n → ℕ) (b p a) :
    decoded w m b (p,leaf a) = view false (pins w m (b,p,leaf a)) := by
  rw [decoded,read_leaf,pins_leaf]
  unfold slotBits
  rw [row_decode]
  rfl

lemma decode (w : Wiring (k+1) n) (t : Twists (k+1) n) (m : Wire k n → ℕ)
    (i : Node (k+1) n) :
    view (lift t i) (exterior (outsideRoad w t) m i) = decoded w m i.1 i.2 := by
  rw [exterior_turn,turn_view]
  obtain ⟨b,p,j⟩ := i
  fin_cases j
  · rfl
  · exact (decode_leaf w m b p false).symm
  · exact (decode_leaf w m b p true).symm

lemma both (w : Wiring (k+1) n) (t : Twists (k+1) n) (m : Wire k n → ℕ) :
    (∑ i, bill (hub i) (lift t i) (exterior (outsideRoad w t) m i)) =
      2 * 73 * Fintype.card (Switch (k+1) n) +
        score t (decoded w m true) + score t (decoded w m false) := by
  simp only [bill,decode,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,show Fintype.card (Node (k+1) n) =
    2 * Fintype.card (Switch (k+1) n) by rw [Fintype.card_prod,Fintype.card_bool]]
  unfold hub lift score
  ring

theorem walk_cost {w : Wiring (k+1) n} {t : Twists (k+1) n} (ht : expensive w t)
    {q : Edge k n → ℕ} (h : (physical w t).Spanning q) :
    2*73*(9*(k+1)*n) + 2*(target*n) ≤ prices q fare := by
  rw [physical_eq] at h
  have hc := spanning_change _ _ h
  let a (i : Node (k+1) n) (r : Fin 6) := q (.inl (i,r))
  let m (e : Wire k n) := q (.inr e)
  have he : q = counts a m := by funext e; cases e <;> rfl
  rw [he] at hc ⊢
  obtain ⟨hv,hu⟩ := spanning_charge (ports w t) (lift t) hc
  simp only [decode] at hv
  rw [both,switch_card] at hu
  have hx (b) : target*n < score t (decoded w m b) :=
    ht _ _ _ _ (fun j => hv (b,j))
  have := hx true
  have := hx false
  omega

end TspWeighted
