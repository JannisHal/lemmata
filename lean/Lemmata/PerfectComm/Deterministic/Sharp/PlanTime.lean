module

public import Lemmata.PerfectComm.Deterministic.Sharp.Clock

@[expose] public section

/-! Uniform clocks for every command in the recursion. -/


noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open Lemmata.PerfectComm Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
  {U V X Y Z D : ∀ i, Finset (α i)} {L : ∀ i, Finset (Finset (α i))}
  {v₁ v₂ v₃ : ∀ i, α i} {μ ν : ∀ i, α i → ℝ} {r z : I → ℝ} {e : I → Bool}

open StabGen.Sharp
variable {F : ∀ i, SimpleGraph (α i)}
variable {H d : I → ℕ}

namespace Ready

theorem block_mono {h j k : ℕ} (le : j ≤ k) :
    Level.block h j ≤ Level.block h k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)

theorem power (c : Ready s α H d) (le : ∀ i, a i ≤ d i)
    (k : I → ℕ) (upper : ∀ i, k i ≤ 60 * Level.block (H i) (a i)) :
    Small s (fun i => 2^(k i)) :=
  c.liftPower k (fun i => (upper i).trans (Nat.mul_le_mul_left _ (block_mono (le i))))

theorem exponent (c : Ready s α H d) (le : ∀ i, a i ≤ d i)
    (k : I → ℕ) (upper : ∀ i, k i ≤ 60 * Level.block (H i) (a i)) :
    Small s k := (c.power le k upper).mono (fun _ => Nat.lt_two_pow_self.le)

theorem anchorPower (c : Ready s α H d) (le : ∀ i, a i ≤ d i) :
    Small s (fun i => 2^Level.anchor (H i) (a i)) := by
  apply c.power le
  intro i
  have b := Level.bit_bound (c.big i)
  have p := Level.scale (c.big i) (a i)
  have t := Level.large (H i) (a i)
  unfold Level.anchor
  omega

theorem drawsPower (c : Ready s α H d) (le : ∀ i, a i ≤ d i) :
    Small s (fun i => 2^Level.draws (H i) (a i)) := by
  apply c.power le
  intro i
  have b := Level.bit_bound (c.big i)
  have t := Level.large (H i) (a i)
  have p := c.big i
  unfold Level.draws
  omega

theorem nextPower (c : Ready s α H d) (le : ∀ i, a i ≤ d i) :
    Small s (fun i => 2^Level.e (H i) (a i+1)) := by
  apply c.power le
  intro i
  rw [Level.e,Level.step]
  have t := Level.large (H i) (a i)
  omega

theorem discount (c : Ready s α H d) (k : Known s a) (le : ∀ i, a i ≤ d i) :
    Known s (fun i => Level.t (H i) (a i)) :=
  ((((Known.nat _ 2).nmul c.kh).nsub k).nsub (Known.nat _ 3) |>.nmul
    (k.npow2 (c.clock.td.mono le))).nadd (Known.nat _ 3)

theorem first (c : Ready s α H d) :
    Known s (fun i => Level.e (H i) 0) ∧ Small s (fun i => Level.e (H i) 0) := by
  simp only [Level.e,Level.base]
  exact ⟨((Known.nat _ 12).nmul c.kh).nadd ((Known.nat _ 5).nmul c.kh),
    ((Small.const _ 12).mul c.th).add ((Small.const _ 5).mul c.th)⟩

theorem plan (c : Ready s α H d) (k : Known s a) (le : ∀ i, a i ≤ d i) :
    PlanClock s α (fun i => Level.plan (H i) (a i)) := by
  have P := k.npow2 (c.clock.td.mono le)
  have P' := c.clock.factor.mono (a:=fun i => 2^a i)
    (fun i => Nat.pow_le_pow_right (by decide) (le i))
  have Z := c.kh.nmul P
  have Z' := c.th.mul P'
  have B : Known s (fun i => Level.bits (H i)) := (Known.nat _ 6).nadd c.kh.digits
  have A : Known s (fun i => Level.anchor (H i) (a i)) :=
    (((Known.nat _ 2).nmul P).nadd B).nadd (Known.nat _ 8)
  have M : Known s (fun i => Level.draws (H i) (a i)) :=
    ((((Known.nat _ 8).nmul Z).nadd c.kh).nadd ((Known.nat _ 2).nmul B)).nadd (Known.nat _ 17)
  have E : Known s (fun i => Level.e (H i) (a i+1)) :=
    ((Known.nat _ 12).nmul (c.kh.nmul ((k.nadd (Known.nat _ 1)).npow2
      ((c.clock.td.mono le).add (Small.const _ 1))))).nadd ((Known.nat _ 5).nmul c.kh)
  have K : Known s (fun i => Level.k (H i) (a i)) :=
    (((Known.nat _ 4).nmul Z).nadd B).nadd (Known.nat _ 5)
  have K' : Small s (fun i => Level.k (H i) (a i)) := by
    apply c.exponent le
    intro i
    have := Level.bit_bound (c.big i)
    have := Level.large (H i) (a i)
    unfold Level.k
    omega
  have A' := c.anchorPower le
  have M' := c.drawsPower le
  have E' := c.nextPower le
  have tA : Small s (fun i => Level.anchor (H i) (a i)) :=
    A'.mono (fun _ => Nat.lt_two_pow_self.le)
  have tM : Small s (fun i => Level.draws (H i) (a i)) :=
    M'.mono (fun _ => Nat.lt_two_pow_self.le)
  have tE : Small s (fun i => Level.e (H i) (a i+1)) :=
    E'.mono (fun _ => Nat.lt_two_pow_self.le)
  refine ⟨?_,M.npow2 tM,M',?_,?_,c.clock.codes⟩
  · exact ⟨c.clock.km,K.nmul (A.npow2 tA),E,(Known.one _).div (A.pow2 tA),
      c.clock.tm,K'.mul A',tE,E',c.clock.bound.mono (fun _ => Nat.le_add_right ..)⟩
  · exact (Known.one _).div ((((Known.nat _ 4).nmul Z).nadd (Known.nat _ 6)).pow2
      (((Small.const _ 4).mul Z').add (Small.const _ 6)))
  · exact (Known.one _).div (((Known.nat _ 2).nmul P).pow2 ((Small.const _ 2).mul P'))

end Ready
end Lemmata.PerfectComm.StabGen.Time
