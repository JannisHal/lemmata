module

public import Lemmata.TspBounds.Weighted.Switch
public import Lemmata.TspBounds.Common.Cuts
public import Lemmata.TspBounds.Common.Relabel

@[expose] public section

namespace Lemmata.TspBounds

/-! Local interface to the weighted six-cycle inequality. The cycle uses
canonical coordinates 0,...,5. A twist exchanges physical ports 3,5. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
abbrev Point (J : Type) := J × Fin 6
abbrev Six := Fin 6 → ℕ
variable {J : Type}

def flip (b : Bool) : Equiv.Perm (Fin 6) := if b then Equiv.swap 3 5 else Equiv.refl _
def turn (t : J → Bool) : Equiv.Perm (Point J) where
  toFun p := (p.1,flip (t p.1) p.2)
  invFun p := (p.1,flip (t p.1) p.2)
  left_inv p := Prod.ext rfl ((by decide +kernel : ∀ b k, flip b (flip b k) = k) _ _)
  right_inv p := Prod.ext rfl ((by decide +kernel : ∀ b k, flip b (flip b k) = k) _ _)

lemma turn_twice (t : J → Bool) (x : Point J) : turn t (turn t x) = x :=
  (turn t).symm_apply_apply x

def cycle6 (J : Type) : Road (Point J) (Point J) := ⟨id,fun p => (p.1,p.2+1)⟩
def length6 (k : Fin 6) : ℕ := if k = 2 ∨ k = 5 then 15 else 7
def inside (a : Six) := ∑ k, a k * length6 k
def outside (d : Six) := ∑ k, d k
def cost6 (a d : Six) := inside a + 15 * outside d
def odd (a : ℕ) : Bool := decide (a % 2 = 1)
def view (t : Bool) (d : Six) : Reading :=
  (odd (d 0),odd (d 2),odd (d (flip t 5)),odd (d (flip t 3)))

lemma sum_six {M : Type} [AddCommMonoid M] (a : Fin 6 → M) :
    (∑ k, a k) = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

lemma inside_eq (a : Six) : inside a = 7*(a 0+a 1+a 3+a 4)+15*(a 2+a 5) := by
  rw [inside,sum_six]
  norm_num [length6]
  omega

lemma odd_false {a : ℕ} : odd a = false ↔ Even a := by
  simp [odd,Nat.even_iff]

lemma odd_add (a b : ℕ) : odd (a+b) = (odd a ^^ odd b) := by
  unfold odd
  rw [Nat.add_mod]
  rcases (show a%2=0 ∨ a%2=1 by omega) with ha|ha <;>
    rcases (show b%2=0 ∨ b%2=1 by omega) with hb|hb <;> simp [ha,hb]

lemma turn_view (t : Bool) (d : Six) : view t (d ∘ flip t) = view false d := by
  cases t <;> rfl

def boundary6 (a d : Six) (f : Fin 6 → Bool) :=
  ∑ k, (a k * (f k ^^ f (k+1)).toNat + d k * (f k).toNat)

structure LocalOK (a d : Six) : Prop where
  blank : d 1 = 0 ∧ d 4 = 0
  degree : ∀ k : Fin 6, ∃ p, a (k-1) + a k + d k = 2*p+2
  cut : ∀ (f : Fin 6 → Bool), (∃ k, f k = true) → 2 ≤ boundary6 a d f

structure Grades (a d : Six) : Prop where
  blank : d 1 = 0 ∧ d 4 = 0
  even : Even (d 0+d 2+d 3+d 5)
  base : 73 ≤ cost6 a d
  cheap : cost6 a d < 87 → TspSwitch.clean (d 0) (d 2) (d 3) (d 5)
  repeated : Even (d 0+d 2) → 88 ≤ cost6 a d
  doubled : (∀ i, Even (d i)) → cost6 a d < 116 → outside d = 2

lemma grades {a d} (h : LocalOK a d) : Grades a d := by
  obtain ⟨h₁,h₄⟩ := h.blank
  have ha := h.degree 0
  have hb := h.degree 1
  have hc := h.degree 2
  have hd := h.degree 3
  have he := h.degree 4
  have hf := h.degree 5
  change ∃ p, a 5+a 0+d 0=2*p+2 at ha
  change ∃ p, a 0+a 1+d 1=2*p+2 at hb
  change ∃ p, a 1+a 2+d 2=2*p+2 at hc
  change ∃ p, a 2+a 3+d 3=2*p+2 at hd
  change ∃ p, a 3+a 4+d 4=2*p+2 at he
  change ∃ p, a 4+a 5+d 5=2*p+2 at hf
  simp only [h₁,h₄,add_zero] at hb he
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  obtain ⟨l,hl⟩ := hd
  obtain ⟨r,hr⟩ := he
  obtain ⟨s,hs⟩ := hf
  have hev : Even (d 0+d 2+d 3+d 5) := by
    obtain ⟨p,hp⟩ := TspSwitch.arm_sum _ _ _ _ _ _ _ _ hi hk _ hj
    obtain ⟨q,hq⟩ := TspSwitch.arm_sum _ _ _ _ _ _ _ _ hl hs _ hr
    clear * - hp hq
    exact ⟨p+q-(a 2+a 5),by omega⟩
  have hu : outside d = d 0+d 2+d 3+d 5 := by simp [outside,sum_six,h₁,h₄]
  have hw : cost6 a d = 7*(a 0+a 1+a 3+a 4)+15*(a 2+a 5+d 0+d 2+d 3+d 5) := by
    rw [cost6,inside_eq,hu]; ring
  have hg := TspSwitch.six _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj hk hl hr hs
  rw [← hw] at hg
  have g₀ := h.cut ![true,true,false,false,false,false] ⟨0,rfl⟩
  have g₁ := h.cut ![false,true,true,false,false,false] ⟨1,rfl⟩
  have g₃ := h.cut ![false,false,false,true,true,false] ⟨3,rfl⟩
  have g₄ := h.cut ![false,false,false,false,true,true] ⟨4,rfl⟩
  have gL := h.cut ![true,true,true,false,false,false] ⟨0,rfl⟩
  have gR := h.cut ![false,false,false,true,true,true] ⟨3,rfl⟩
  have gB := h.cut (fun _ => true) ⟨0,rfl⟩
  norm_num [boundary6,sum_six,h₁,h₄,Fin.reduceFinMk] at g₀ g₁ g₃ g₄ gL gR gB
  obtain ⟨a₀,a₁,a₂,a₃⟩ := hg (by clear * - g₀; omega) (by clear * - g₁; omega)
    (by clear * - g₃; omega) (by clear * - g₄; omega) (by clear * - gL; omega)
    (by clear * - gR; omega) (by clear * - gB; omega)
  refine ⟨h.blank,hev,a₀,a₁,?_,?_⟩
  · rintro ⟨e,he⟩
    exact a₂ e (by rw [two_mul]; exact he)
  · intro hn hc
    obtain ⟨e,he⟩ := hn 0
    obtain ⟨f,hf⟩ := hn 2
    obtain ⟨g,hg⟩ := hn 3
    obtain ⟨u,hu'⟩ := hn 5
    rw [hu]
    exact a₃ e f g u (by rw [two_mul]; exact he) (by rw [two_mul]; exact hf)
      (by rw [two_mul]; exact hg) (by rw [two_mul]; exact hu') hc

end TspWeighted
