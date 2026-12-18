module

public import Lemmata.PerfectComm.Paper.Time.Scale

@[expose] public section

/-! Bounds on the number of draws, number of tests and sizes of all numerical loops. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated hiding width
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

open Lemmata.PerfectComm (digits Perfect)
open Paper.Schedule (progress Profile)
variable {u d j : I → ℕ}
open Paper (width sparsity)

theorem Known.sparsity (w : Known s a) (z : Known s b) :
    Known s (fun i => sparsity (a i) (b i)) :=
  (((Known.nat s 8).nmul w).nadd ((Known.nat s 9).nmul z)).nadd (Known.nat s 40)

theorem JointClock.make {x y z : I → ℕ}
    (v : Known s (fun i => (univ : Finset (α i))))
    (eq : ∀ i, s.scale i = rowscale (Fintype.card (α i)))
    (km : Known s m) (ka : Known s a) (kb : Known s b) (kx : Known s x)
    (ky : Known s y) (kz : Known s z)
    (mb : ∀ i, m i ≤ 1024*logLength (α i)) (tm : Small s m)
    (ab : ∀ i, a i ≤ s.scale i) (bb : ∀ i, b i ≤ s.scale i)
    (xb : ∀ i, x i ≤ 4*s.scale i) (yb : ∀ i, y i ≤ s.scale i)
    (zb : ∀ i, z i ≤ 100*s.scale i) :
    JointClock s α (fun i => Det.scheme (m i) (a i) (x i) (b i) (y i) (z i)) := by
  have cmp (i) : 2*m i ≤ 2*1024*digits (digits (Fintype.card (α i))) :=
    (Nat.mul_le_mul_left 2 (mb i)).trans_eq (Nat.mul_assoc ..).symm
  have B : ChoiceBound s α (fun i => 4*(2*m i)+12) := by
    refine ⟨8*1024+12,fun i => ?_⟩
    rw [budget,eq]
    exact query_size (cmp i)
  have size : Small s (fun i =>
      (2*m i * (Fintype.card (α i)+1)^(4*m i+10)+1)^(2*m i)) := by
    refine ⟨(10*1024+12)*(2*1024),fun i => ?_⟩
    rw [budget,eq]
    apply le_trans _ (code_size (cmp i))
    dsimp only
    gcongr <;> omega
  have ck : Known s (fun i => Det.k (x i) (b i)) :=
    ((((Known.nat s 2).nmul kx).nadd kb).nadd (Known.nat s 5)).nadd (Known.nat s 2)
  have nk (i) : Det.k (x i) (b i) ≤ 16*s.scale i := by
    have := xb i; have := bb i; have := s.positive i
    unfold Det.k intermediate
    omega
  have tk := ((Small.const s 16).mul (Small.scale s)).mono nk
  have K := (((Known.nat s 2).nmul ka).nadd kb).nadd (Known.nat s 10)
  have th (i) : 2*a i + b i + 10 ≤ 13*s.scale i := by
    have := ab i; have := bb i; have := s.positive i; omega
  have T := ((Small.const s 13).mul (Small.scale s)).mono th
  have M := ((((Known.nat s 4).nmul kx).nadd ky).nadd
    ((Known.nat s 2).nmul kb)).nadd (Known.nat s 24)
  have td (i) : 4*x i+y i+2*b i+24 ≤ 43*s.scale i := by
    have := xb i; have := yb i; have := bb i; have := s.positive i; omega
  have tz := ((Small.const s 100).mul (Small.scale s)).mono zb
  have tx := ((Small.const s 4).mul (Small.scale s)).mono xb
  have ca := (Known.nat s 2).nmul ka
  have cr := ((Known.nat s 2).nmul kx).nadd (Known.nat s 8)
  refine ⟨⟨⟨km,ck.nmul (K.npow2 T),kz,(Known.one s).div (K.pow2 T),tm,tk.mul
    (Small.big s 13 th),tz,Small.big s 100 zb,B.mono (fun _ => by dsimp only [Det.scheme]; omega)⟩,
    ck,tk,Small.big s 16 nk⟩,M.npow2 (((Small.const s 43).mul (Small.scale s)).mono td),
    Small.big s 43 td,?_,?_,JointCodes.of_bound v km tm (B.mono (fun _ => by dsimp only [Det.scheme]; omega)) size⟩
  · exact (Known.one s).div (cr.pow2 (((Small.const s 2).mul tx).add (Small.const _ 8)))
  · exact (Known.one s).div (ca.pow2 ((Small.const s 2).mul ((Small.scale s).mono ab)))

def params (u J i : ℕ) :=
  Det.scheme (listSize u) (2^i) (Schedule.progress u i) (width u) J
    (sparsity (Schedule.progress u (i+1)) (width u))

theorem Chart.plan (h : Chart s α d u) (v : Known s (fun i => (univ : Finset (α i))))
    (k : Known s j) (lt : ∀ i, j i < d i) :
    JointClock s α (fun i => params (u i) (logLength (α i)) (j i)) := by
  have ti (i r) (le : r ≤ d i) : Schedule.progress (u i) r ≤ 4*s.scale i :=
    (Det.progress_le (h.profile i) le).trans (Nat.mul_le_mul_left _ (h.length_bound i))
  have b (i) := (h.profile i).b_high.trans (h.log_bound i)
  have le (i) := (lt i).le
  have next := h.progress (k.nadd (Known.nat s 1)) lt
  apply JointClock.make v h.scale ((Known.nat s 1024).nmul h.ku) (k.npow2 (h.td.mono le))
    h.ku.width (h.progress k le) v.fcard.digits.digits (next.sparsity h.ku.width)
    (fun i => Nat.mul_le_mul_left _ (h.profile i).u_high) ((Small.const s 1024).mul h.tu)
    _ b (fun i => ti i _ (le i)) h.log_bound
  · intro i
    have := ti i (j i+1) (lt i)
    have := s.positive i
    have := b i
    unfold sparsity
    omega
  · intro i
    have := ti i _ (le i)
    have := (h.profile i).growth (le i)
    omega

end Lemmata.PerfectComm.StabGen.Time
