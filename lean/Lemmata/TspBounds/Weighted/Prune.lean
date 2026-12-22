module

public import Lemmata.TspBounds.Weighted.Doubled

@[expose] public section

namespace Lemmata.TspBounds

/-! Removing both copies of a sole exit preserves every parity and keeps
the residual switches connected. Internal edges of removed switches are
irrelevant to the induction, and may be left in place. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {J E : Type} [DecidableEq J] [DecidableEq E] [Fintype E]
variable {m : E → ℕ} {e : E} (G : Road (Point J) E)

def discard (m : E → ℕ) (e : E) (b : E) := if b = e then 0 else m b

omit [Fintype E] in
lemma discard_split (h : m e = 2) : m = discard m e + Pi.single e 2 := by
  funext b
  simp [discard,Pi.single_apply]
  split <;> simp_all

lemma discard_deg (h : m e = 2) (x : Point J) :
    G.deg m x = G.deg (discard m e) x + 2 * G.inc e x := by
  conv => lhs; rw [discard_split h,deg_add]
  simp [deg,Pi.single_apply,ite_mul]

lemma discard_sum (h : m e = 2) :
    (∑ b, m b) = (∑ b, discard m e b) + 2 := by
  conv => lhs; rw [discard_split h]
  simp [sum_add_distrib,Pi.single_apply]

lemma discard_view (h : m e = 2) (t : Bool) (i : J) :
    view t (exterior G m i) = view t (exterior G (discard m e) i) := by
  have he (k) : odd (exterior G m i k) = odd (exterior G (discard m e) i k) := by
    unfold exterior
    rw [discard_deg G h,odd_add,odd_false.mpr (even_two_mul _)]
    simp
  simp only [view,he]

variable [Fintype J] {G} {hub : J → Bool} {i : J} {a : J → Six} {L : Finset J}

theorem Live.prune (h : Live G hub L a m) (p : Ports G hub) (hi : hub i = true)
    (ht : meets G i e) (he : m e = 2) (hs : ∀ b, b ≠ e → meets G i b → m b = 0) :
    Live G hub (L.erase i) a (discard m e) := by
  refine ⟨fun j hj => mem_erase.mpr ⟨fun h => by subst j; simp [hi] at hj, h.keeps _ hj⟩,?_,?_⟩
  · rintro ⟨j,k⟩
    have hh := h.even (j,k)
    rw [degree,exterior,discard_deg G he,Nat.even_iff] at hh
    rw [degree,exterior,Nat.even_iff]
    omega
  · intro f hf x y hx hy
    let r := if (G.src e).1 = i then G.dst e else G.src e
    let g (v : Point J) := if v.1 = i then f r else f v
    have hu : (circuit G).Stable (counts a m) g := by
      rintro (z|b) hb
      · change g z ↔ g (z.1,z.2+1)
        by_cases hz : z.1 = i
        · simp [g,hz]
        · simpa only [g,ite_eq_right hz] using
            (show f z ↔ f (z.1,z.2+1) from hf (.inl z) hb)
      · change 0 < m b at hb
        change g (G.src b) ↔ g (G.dst b)
        by_cases hn : b = e
        · subst b
          have hd := p.separate e
          rcases ht with ha|ha
          · simp [g,r,ha]
          · have hh : (G.src e).1 ≠ i := fun h => hd (h.trans ha.symm)
            simp [g,r,ha,hh]
        have hn' : ¬ meets G i b := fun h => hb.ne' (hs b hn h)
        simp only [meets,not_or] at hn'
        simp only [g,ite_eq_right hn'.1,ite_eq_right hn'.2]
        exact hf (.inr b) (show 0 < discard m e b by simp [discard,hn,hb])
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    obtain ⟨hy',hy⟩ := mem_erase.mp hy
    simpa [g,hx',hy'] using h.linked g hu x y hx hy

end TspWeighted
