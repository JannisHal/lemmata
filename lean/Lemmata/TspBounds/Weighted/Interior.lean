module

public import Lemmata.TspBounds.Weighted.Six

@[expose] public section

namespace Lemmata.TspBounds

/-! Local degrees and cuts inside an arbitrary assembly of six-cycles.
Exterior edges join distinct switches. This is the one place where
we use all the required cuts of a partially pruned walk. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]
variable (G : Road (Point J) E) (hub : J → Bool)

def circuit (G : Road (Point J) E) := (cycle6 J).join G
def counts (a : J → Six) (m : E → ℕ) : Point J ⊕ E → ℕ :=
  Sum.elim (fun p => a p.1 p.2) m
def exterior (m : E → ℕ) (i : J) : Six := fun k => G.deg m (i,k)

structure Ports : Prop where
  separate : ∀ e, (G.src e).1 ≠ (G.dst e).1
  blank : ∀ m i, exterior G m i 1 = 0 ∧ exterior G m i 4 = 0
  unique : ∀ i, hub i = true → ∀ k, exterior G (fun _ => 1) i k ≤ 1
  others : ∀ i, ∃ j, hub j = false ∧ j ≠ i

structure Live (L : Finset J) (a : J → Six) (m : E → ℕ) : Prop where
  keeps : ∀ i, hub i = false → i ∈ L
  even : ∀ v, Even ((circuit G).deg (counts a m) v)
  linked : ∀ f, (circuit G).Stable (counts a m) f →
    ∀ x y, x.1 ∈ L → y.1 ∈ L → (f x ↔ f y)

lemma cycle_degree (a : J → Six) (i : J) (k : Fin 6) :
    (cycle6 J).deg (fun p => a p.1 p.2) (i,k) = a i (k-1) + a i k := by
  have he (p : Point J) : (i,k) = (p.1,p.2+1) ↔ (i,k-1) = p := by
    cases p; simp [sub_eq_iff_eq_add]
  simp [deg,inc,mark,cycle6,mul_add,mul_ite,sum_add_distrib,he,add_comm]
  rw [add_comm, sum_eq_single (i,k)]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

lemma degree (a : J → Six) (m : E → ℕ) (i : J) (k : Fin 6) :
    (circuit G).deg (counts a m) (i,k) = a i (k-1) + a i k + exterior G m i k := by
  rw [circuit,deg_join]
  exact congrArg (· + exterior G m i k) (cycle_degree a i k)

def part6 (i : J) (f : Fin 6 → Bool) (x : Point J) := x.1 = i ∧ f x.2 = true

lemma jump_bit (p q : Bool) : jump (· = true) p q = (p ^^ q).toNat := by
  cases p <;> cases q <;> simp [jump]

omit [DecidableEq J] in
lemma cycle_cut (a : J → Six) (i : J) (f : Fin 6 → Bool) :
    (cycle6 J).cross (fun p => a p.1 p.2) (part6 i f) =
      ∑ k, a i k * (f k ^^ f (k+1)).toNat := by
  rw [cross,Fintype.sum_prod_type,sum_eq_single i]
  · refine sum_congr rfl fun k _ => ?_
    have ht : jump (part6 i f) (i,k) (i,k+1) = jump (· = true) (f k) (f (k+1)) := by
      simp [jump,part6]
    exact congrArg (a i k * ·) (ht.trans (jump_bit _ _))
  · intro j _ hj
    simp [cycle6,part6,jump,hj]
  · simp

lemma outer_cut (sep : ∀ e, (G.src e).1 ≠ (G.dst e).1)
    (m : E → ℕ) (i : J) (f : Fin 6 → Bool) :
    G.cross m (part6 i f) = ∑ k, exterior G m i k * (f k).toNat := by
  let g (x : Point J) := if x.1 = i then (f x.2).toNat else 0
  have he (e) : jump (part6 i f) (G.src e) (G.dst e) = g (G.src e) + g (G.dst e) := by
    have hh := sep e
    by_cases hs : (G.src e).1 = i
    · have hd : (G.dst e).1 ≠ i := fun h => hh (hs.trans h.symm)
      cases ha : f (G.src e).2 <;> simp [g,jump,part6,hs,hd,ha]
    · by_cases hd : (G.dst e).1 = i
      · cases ha : f (G.dst e).2 <;> simp [g,jump,part6,hs,hd,ha]
      · simp [g,jump,part6,hs,hd]
  simp only [cross,he,← deg_test]
  rw [Fintype.sum_prod_type,sum_eq_single i]
  · simp [g,exterior]
  · intro j _ hj
    simp [g,hj]
  · simp

lemma switch_cut (sep : ∀ e, (G.src e).1 ≠ (G.dst e).1)
    (a : J → Six) (m : E → ℕ) (i : J) (f : Fin 6 → Bool) :
    (circuit G).cross (counts a m) (part6 i f) = boundary6 (a i) (exterior G m i) f := by
  rw [circuit,cross_join,boundary6,sum_add_distrib]
  exact congrArg₂ (· + ·) (cycle_cut a i f) (outer_cut G sep m i f)

variable {G hub} {L : Finset J} {a : J → Six} {m : E → ℕ}

lemma Live.cut (h : Live G hub L a m) (f : Point J → Prop) {x y : Point J}
    (hx : x.1 ∈ L) (hy : y.1 ∈ L) (fx : f x) (fy : ¬ f y) :
    2 ≤ (circuit G).cross (counts a m) f := by
  let R := circuit G
  let b := counts a m
  have he := cross_even h.even f
  suffices hh : 0 < R.cross b f by
    change 0 < (circuit G).cross (counts a m) f at hh
    rw [Nat.even_iff] at he
    omega
  by_contra hn
  apply fy
  refine (h.linked f ?_ x y hx hy).mp fx
  intro e hp
  by_contra heq
  have hu := single_le_sum (f := fun z => b z * jump f (R.src z) (R.dst z))
    (fun _ _ => Nat.zero_le _) (mem_univ e)
  rw [jump_one _ _ _ heq,mul_one] at hu
  exact hn (hp.trans_le hu)

lemma Live.positive (h : Live G hub L a m) {x y : Point J}
    (hx : x.1 ∈ L) (hy : y.1 ∈ L) (hne : x ≠ y) :
    0 < (circuit G).deg (counts a m) x := by
  by_contra hn
  apply hne.symm
  refine (h.linked (· = x) ?_ x y hx hy).mp rfl
  intro e he
  exact iff_of_false (fun hs => hn (he.trans_le ((circuit G).deg_at (counts a m) e x (.inl hs))))
    (fun hd => hn (he.trans_le ((circuit G).deg_at (counts a m) e x (.inr hd))))

theorem Live.localOK (h : Live G hub L a m) (p : Ports G hub) (i : J) (hi : i ∈ L) :
    LocalOK (a i) (exterior G m i) := by
  obtain ⟨j,hj,hne⟩ := p.others i
  have hm := h.keeps _ hj
  refine ⟨p.blank _ _,?_,?_⟩
  · intro k
    have hp := h.positive (x := (i,k)) (y := (j,0)) hi hm (fun h => hne (congrArg Prod.fst h.symm))
    obtain ⟨u,hu⟩ := h.even (i,k)
    rw [degree] at hp hu
    exact ⟨u-1,by omega⟩
  · rintro f ⟨k,hk⟩
    rw [← switch_cut G p.separate]
    exact h.cut (part6 i f) (x := (i,k)) (y := (j,0)) hi hm ⟨rfl,hk⟩ (fun hh => hne hh.1)

end TspWeighted
