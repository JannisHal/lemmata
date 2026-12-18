module

public import Lemmata.PerfectComm.Deterministic.Sharp.HalveTime

@[expose] public section

/-! Computing the depth and bounding all clocks with the same
scale. The multiplier 60 controls the width, the test family and
the maximum sampling exponent. -/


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

theorem Known.sharpDepth (h : Known s a) (t : Small s a) :
    Known s (fun i => Level.depth (a i)) := by
  have K := h.digits.nadd (Known.nat _ 1)
  have T := (t.add (Small.const s 1)).add (Small.const _ 1)
  have R := K.rangeSet (T.mono
    (fun _ => Nat.add_le_add_right (Nat.add_le_add_right (Nat.log_le_self _ _) _) _))
  let good := fun i j => a i ≤ Lemmata.PerfectComm.digits (a i)*2^j
  have P := R.filter good (by
    intro J w f d u k m
    have B := (R.short.card.pull d).mono (a:=u)
      (fun j => by simpa using (mem_range.mp (m j)).le)
    exact (h.pull d).nle ((h.digits.pull d).nmul (k.npow2 B)))
  let A := fun i => (Finset.range (Lemmata.PerfectComm.digits (a i)+1)).filter (good i)
  have L := P.filter
    (fun i j => ∀ u ∈ A i, j ≤ u) (by
      intro J w f d u k _
      apply (P.pull d).all
      intro K z g b v m _
      exact (k.pull b).nle m)
  have mem (i : I) : Level.depth (a i) ∈ A i :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Level.depth_le _)),Nat.find_spec _⟩
  apply L.unique
  · intro i
    exact mem_filter.mpr ⟨mem i,fun _ m => Nat.find_min' _ (mem_filter.mp m).2⟩
  · intro i y hy
    obtain ⟨m,le⟩ := mem_filter.mp hy
    exact Nat.le_antisymm (le _ (mem i)) (Nat.find_min' _ (mem_filter.mp m).2)

structure Ready (s : World I) (α : I → Type) [∀ i, Fintype (α i)] [∀ i, Codec (α i)]
    (H d : I → ℕ) : Prop where
  clock : Clock s α (fun i => Level.width (H i)) d
  kh : Known s H
  th : Small s H
  big : ∀ i, 28 ≤ H i

theorem Ready.pull (c : Ready s α H d) (r : Refines t s f) :
    Ready t (fun j => α (f j)) (fun j => H (f j)) (fun j => d (f j)) :=
  ⟨c.clock.pull r,c.kh.pull r,c.th.pull r,fun _ => c.big _⟩

theorem ready (v : Known s (fun i => (univ : Finset (α i))))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i)))
    (big : ∀ i, 28 ≤ digits (digits (Fintype.card (α i)))) :
    Ready s α (fun i => digits (digits (Fintype.card (α i))))
      (fun i => Level.depth (digits (Fintype.card (α i)))) := by
  let n := fun i => Fintype.card (α i)
  let L := fun i => digits (n i)
  let H := fun i => digits (L i)
  let d := fun i => Level.depth (L i)
  let m := fun i => Level.width (H i)
  have hl : Known s L := v.fcard.digits
  have tl : Small s L := (Small.scale _).mono (fun i => (length_le _).trans_eq (eq i).symm)
  have kh : Known s H := hl.digits
  have th : Small s H := (tl.add (Small.const _ 1)).mono
    (fun i => Nat.succ_le_succ (Nat.log_le_self _ _))
  have kd : Known s d := hl.sharpDepth tl
  have td : Small s d := th.mono (fun _ => Level.depth_le _)
  have km : Known s m := (Known.nat s 60).nmul kh
  have tm : Small s m := (Small.const s 60).mul th
  have cmp (i : I) : m i ≤ 2*30*digits (digits (n i)) := le_rfl
  have b : ChoiceBound s α (fun i => 4*m i+12) := by
    refine ⟨8*30+12,fun i => ?_⟩
    rw [budget,eq]
    exact query_size (cmp i)
  have many : Small s (fun i => (m i * (n i+1)^(4*m i+12)+1)^m i) := by
    refine ⟨(10*30+12)*(2*30),fun i => ?_⟩
    rw [budget,eq]
    exact code_size (cmp i)
  have pos (i) : 1 ≤ m i := Nat.mul_pos (by decide) (digits_pos _)
  refine ⟨⟨km,kd,tm,td,pos,?_,b,AllCodes.of_bound v km tm b many⟩,kh,th,big⟩
  apply Small.big _ 120
  intro i
  rw [eq]
  have low := (Level.limits (big i)).2.1
  apply (show m i * 2^d i ≤ 60*(2*L i) by
    rw [show m i = 60*H i from rfl,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 60 low).trans
  exact (Nat.mul_le_mul_left 60 (Nat.mul_le_mul_left 2 (length_le _))).trans_eq
    (by rw [← Nat.mul_assoc])

namespace Ready

theorem liftPower (c : Ready s α H d) (k : I → ℕ)
    (le : ∀ i, k i ≤ 60 * Level.block (H i) (d i)) : Small s (fun i => 2^(k i)) := by
  apply c.clock.power.mono
  intro i
  rw [Level.width,Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (le i)

theorem powerSeed (c : Ready s α H d) :
    Small s (fun i => 2^(Level.e (H i) 0 + Level.width (H i))) := by
  apply (c.clock.power.pow 2).mono
  intro i
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Level.e,Level.base,Level.width]
  have l := Nat.le_mul_of_pos_right (60*H i) (by positivity : 0 < (2:ℕ)^d i)
  omega

end Ready
end Lemmata.PerfectComm.StabGen.Time
