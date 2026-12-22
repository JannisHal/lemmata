module

public import Lemmata.TspBounds.Weighted.Interior
public import Lemmata.TspBounds.Weighted.Assess

@[expose] public section

namespace Lemmata.TspBounds

/-! Degree one at each hub port makes a shortfall a genuine doubled
edge. This deduction would be invalid at a triangle port. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {J E : Type} [DecidableEq J] [Fintype E]
variable {G : Road (Point J) E} {hub : J → Bool} {i : J} {m : E → ℕ}

def meets (G : Road (Point J) E) (i : J) (e : E) :=
  (G.src e).1 = i ∨ (G.dst e).1 = i

lemma sum_saturated {f : E → ℕ} {e : E} (h : (∑ a, f a) ≤ f e) (b : E) (hne : b ≠ e) :
    f b = 0 := by
  classical
  have hh := single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne,mem_univ b⟩ : b ∈ univ.erase e)
  rw [← sum_erase_add _ _ (mem_univ e)] at h
  omega

lemma degree_unique {x : Point J} (h : G.deg (fun _ => 1) x ≤ 1) (e : E)
    (he : G.src e = x ∨ G.dst e = x) (m : E → ℕ) : G.deg m x = m e := by
  have hi : 1 ≤ G.inc e x := by rcases he with he | he <;> simp [inc,mark,he]
  have hs : (∑ a, G.inc a x) ≤ 1 := by simpa [deg] using h
  have hv := single_le_sum (f := fun a => G.inc a x) (fun _ _ => Nat.zero_le _) (mem_univ e)
  have heq : G.inc e x = 1 := by omega
  rw [deg,sum_eq_single e]
  · simp [heq]
  · intro b _ hn
    rw [sum_saturated (hs.trans hi) b hn,mul_zero]
  · simp

lemma even_incident (p : Ports G hub) (hi : hub i = true) (h : ∀ k, Even (exterior G m i k))
    (e : E) (he : meets G i e) : Even (m e) := by
  obtain ⟨k,hk⟩ : ∃ k, G.src e = (i,k) ∨ G.dst e = (i,k) := by
    rcases he with he|he
    · exact ⟨_,.inl (Prod.ext he rfl)⟩
    · exact ⟨_,.inr (Prod.ext he rfl)⟩
  rw [← degree_unique (p.unique i hi k) e hk m]
  exact h k


def exits (G : Road (Point J) E) (m : E → ℕ) (i : J) (e : E) :=
  m e * jump (part6 i (fun _ => true)) (G.src e) (G.dst e)

lemma exits_eq (p : Ports G hub) (m : E → ℕ) (e : E) (he : meets G i e) :
    exits G m i e = m e := by
  have hn := p.separate e
  have hh : ¬ (part6 i (fun _ => true) (G.src e) ↔ part6 i (fun _ => true) (G.dst e)) := by
    simp [part6]; unfold meets at he; grind
  rw [exits,jump_one _ _ _ hh,mul_one]

variable [Fintype J]

lemma exits_sum (p : Ports G hub) (m : E → ℕ) (i : J) :
    (∑ e, exits G m i e) = outside (exterior G m i) := by
  simpa [cross,outside,exits] using outer_cut G p.separate m i (fun _ => true)

theorem doubled (p : Ports G hub) (hi : hub i = true) (h : ∀ k, Even (exterior G m i k))
    (ho : outside (exterior G m i) = 2) :
    ∃ e, meets G i e ∧ m e = 2 ∧ ∀ b, b ≠ e → meets G i b → m b = 0 := by
  have hs := (exits_sum p m i).trans ho
  obtain ⟨e,he⟩ : ∃ e, exits G m i e ≠ 0 := by
    by_contra! hz
    simp [hz] at hs
  have hm : meets G i e := by
    by_contra hn
    simp [meets] at hn
    simp [exits,jump,part6,hn] at he
  have ha := exits_eq p m e hm
  obtain ⟨k,hk⟩ := even_incident p hi h e hm
  have hb := single_le_sum (f := exits G m i) (fun _ _ => Nat.zero_le _) (mem_univ e)
  refine ⟨e,hm,by omega,?_⟩
  intro b hn hm'
  rw [← exits_eq p m b hm']
  exact sum_saturated (by omega) b hn

end TspWeighted
