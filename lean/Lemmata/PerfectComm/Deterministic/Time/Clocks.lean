module

public import Lemmata.PerfectComm.Deterministic.Time.Both
public import Lemmata.PerfectComm.Deterministic.Generate

@[expose] public section

/-! A common budget for the clocks at all levels. The recursion depth
is a computed input parameter. There is no nonuniform choice of a
program for each depth. -/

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
variable {C : I → Slot} {P : I → Plan}

variable {m d : I → ℕ}

structure Clock (s : World I) (α : I → Type) [∀ i, Fintype (α i)] [∀ i, Codec (α i)]
    (m d : I → ℕ) : Prop where
  km : Known s m
  kd : Known s d
  tm : Small s m
  td : Small s d
  pos : ∀ i, 1 ≤ m i
  power : Small s (fun i => 2^(m i*2^d i))
  bound : ChoiceBound s α (fun i => 4*m i+12)
  codes : AllCodes s α m

namespace Clock

theorem pull (c : Clock s α m d) (r : Refines t s f) :
    Clock t (fun j => α (f j)) (fun j => m (f j)) (fun j => d (f j)) :=
  ⟨c.km.pull r,c.kd.pull r,c.tm.pull r,c.td.pull r,fun _ => c.pos _,c.power.pull r,
    c.bound.pull r,c.codes.pull r⟩

theorem factor (c : Clock s α m d) : Small s (fun i => 2^(d i)) :=
  c.power.mono (fun i => (Nat.le_mul_of_pos_left _ (c.pos i)).trans
    (Nat.lt_two_pow_self (n:=m i * 2^d i)).le)

theorem base (c : Clock s α m d) : Small s (fun i => 2^(260*m i)) := by
  apply (c.power.pow 260).mono
  intro i
  rw [← pow_mul,Nat.mul_comm 260]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))

theorem plan (c : Clock s α m d) (k : Known s a) (le : ∀ i, a i ≤ d i) :
    PlanClock s α (fun i => Params.plan (m i) (4*2^(a i)) (m i*2^(a i))) := by
  have K := k.npow2 (c.td.mono le)
  have B : Small s (fun i => 2^(a i)) :=
    c.factor.mono (fun i => Nat.pow_le_pow_right (by decide) (le _))
  have A := (Known.nat s 4).nmul K
  have X := c.km.nmul K
  have A' := (Small.const s 4).mul B
  have X' := c.tm.mul B
  have two := Known.nat s 2
  have t := Small.const s 2
  have R := (two.nmul A).nadd (two.nmul c.km)
  have R' := (t.mul A').add (t.mul c.tm)
  have Rpow : Small s (fun i => 2^(2*(4*2^(a i))+2*m i)) := by
    apply (c.power.pow 10).mono
    intro i
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have l := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le i)).trans
      (Nat.le_mul_of_pos_left _ (c.pos i))
    have r := Nat.le_mul_of_pos_right (m i) (by positivity : 0 < (2:ℕ)^d i)
    omega
  have high (u : ℕ) : Small s (fun i => 2^(u*(m i*2^(a i)))) := by
    apply (c.power.pow u).mono
    intro i
    rw [← pow_mul,Nat.mul_comm u]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le i))))
  refine ⟨?_,((Known.nat _ 32).nmul X).npow2 ((Small.const s 32).mul X'),high 32,
    (Known.one _).div (((Known.nat _ 12).nmul X).pow2 ((Small.const s 12).mul X')),
    (Known.one _).div ((two.nmul A).pow2 (t.mul A')), c.codes⟩
  exact ⟨c.km,((Known.nat _ 16).nmul X).nmul (R.npow2 R'),(Known.nat _ 512).nmul X,
    (Known.one _).div (R.pow2 R'),c.tm,((Small.const s 16).mul X').mul Rpow,
    (Small.const s 512).mul X',high 512,c.bound.mono (fun _ => Nat.le_add_right ..)⟩

end Clock

theorem Known.depth (h : Known s a) (t : Small s a) :
    Known s (fun i => StabGen.depth (a i)) := by
  have K := h.digits.nadd (Known.nat _ 1)
  have T := (t.add (Small.const s 1)).add (Small.const _ 1)
  have R := K.rangeSet (T.mono
    (fun _ => Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_le_self _ _) _) _))
  have P := R.filter (fun i j => fits (a i) j) (by
    intro J w f d u k m
    have B := (R.short.card.pull d).mono (a:=u)
      (fun j => by simpa using (mem_range.mp (m j)).le)
    exact (h.pull d).nle ((k.nadd (Known.nat _ 1)).nmul (k.npow2 B)))
  have L := P.filter
    (fun i j => ∀ u ∈ (Finset.range (Lemmata.PerfectComm.digits (a i)+1)).filter (fits (a i)), j ≤ u) (by
      intro J w f d u k _
      apply (P.pull d).all
      intro K z g b v m _
      exact (k.pull b).nle m)
  have mem (i : I) : StabGen.depth (a i) ∈ (Finset.range (Lemmata.PerfectComm.digits (a i)+1)).filter (fits (a i)) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (depth_le _)),Nat.find_spec _⟩
  apply L.unique
  · intro i
    simp only [mem_filter]
    exact ⟨mem_filter.mp (mem i),fun _ m => Nat.find_min' _ m.2⟩
  · intro i y hy
    simp only [mem_filter] at hy
    exact Nat.le_antisymm (hy.2 _ (mem_filter.mp (mem i))) (Nat.find_min' _ hy.1.2)

end Lemmata.PerfectComm.StabGen.Time
