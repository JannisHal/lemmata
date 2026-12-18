module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Votes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read the retained exterior degrees separately on each triangle and
each wire. All ends of a retained exterior edge lie in the same part.
A bad row or a change along a path needs at least one dissenting vote.
-/

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] [Fintype E] {p : ℕ}
  (P : Plan J E X) (s : Side E → Bool) (C : Circuit (Town E p))

lemma triangle (j : J) :
    parity univ (fun c => P.readBit s C (rowPort p s (P.atRow j c))) = false := by
  let T := fun c => rowPort p s (P.atRow j c)
  let G := P.extGraph s C
  have ht : Function.Injective T := by
    intro c d h
    exact P.at_inj j (congrArg Prod.fst ((pin_inj _ _ _ _ _).mp h).1)
  have he (c : Color) : G.count (T c) (univ.image T) = G.deg (T c) := by
    apply G.count_eq_deg
    intro y hy
    obtain ⟨a,rfl,ha⟩ := P.public_out (P.live s C hy)
    have hr := ha.1
    rw [P.row_at] at hr
    refine mem_image.mpr ⟨P.color a.1,mem_univ _,?_⟩
    simp [T,hr]
  obtain ⟨k,hk⟩ := G.double_edges (univ.image T)
  rw [sum_image ht.injOn] at hk
  simp only [he] at hk
  change parity univ (fun c => oddBit (G.deg (T c))) = false
  simp only [parity,bit_toNat,decide_eq_false_iff_not]
  rw [sum_parity (g := fun c => G.deg (T c)) (by simp),hk]
  omega

lemma row_error {b : Cube J} (hs : P.Signals b s) (w : Cube E) (j : J)
    (hj : b j ≠ parity (P.G.row j) w) :
    1 ≤ ∑ c, P.rowLoss s C w (P.atRow j c) := by
  by_contra! h
  have hz : (∑ c, P.rowLoss s C w (P.atRow j c)) = 0 := by omega
  have ht (c : Color) : P.readBit s C (rowPort p s (P.atRow j c)) =
      (w (P.atRow j c).1 ^^ s (P.atRow j c)) := by
    have hu := sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hz c (mem_univ c)
    simpa [rowLoss,dissent,mismatch,rowPort] using hu
  have he := P.triangle s C j
  simp_rw [ht] at he
  rw [sum_xor,hs.1,← P.parity_eq] at he
  cases hx : b j <;> cases hy : parity (P.G.row j) w <;> simp [hx,hy] at he hj

lemma wire_degree {a c : Side E} (h : P.O.wire a c) :
    (P.extGraph s C).deg (privatePort p s a) =
      (P.extGraph s C).w (privatePort p s a) (privatePort p s c) := by
  rw [← (P.extGraph s C).count_eq_deg (S := {privatePort p s c})]
  · simp [SubtourFree.count]
  · intro y hy
    obtain ⟨d,rfl,hd⟩ := P.private_out (P.live s C hy)
    simp [P.O.unique_wire hd h]

lemma wire_error {b : Cube J} (hs : P.Signals b s) (w : Cube E)
    {a c : Side E} (h : P.O.wire a c) (hn : w a.1 ≠ w c.1) :
    1 ≤ P.wireLoss s C w a + P.wireLoss s C w c := by
  have he : P.readBit s C (privatePort p s a) = P.readBit s C (privatePort p s c) := by
    rw [readBit,readBit,P.wire_degree s C h,P.wire_degree s C (P.O.symm h),
      (P.extGraph s C).symm]
  change 1 ≤ mismatch (P.readBit s C (privatePort p s a)) (w a.1 ^^ !s a) +
    mismatch (P.readBit s C (privatePort p s c)) (w c.1 ^^ !s c)
  rw [he,hs.2 h]
  unfold mismatch
  split_ifs with h1 h2
  · exact (hn (by simpa using h1.symm.trans h2)).elim
  all_goals omega

end Plan

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] [Fintype E] {p : ℕ}
  (P : Plan J E X) {s : Side E → Bool} (C : Circuit (Town E p))
  {b : Cube J} (hs : P.Signals b s)

include hs

lemma marks_le (w : Cube E) :
    (P.O.marks w).card ≤ ∑ a, P.wireLoss s C w a := by
  let M := P.O.marks w
  have hn (i : E) (hi : i ∈ M) : P.O.prev i ≠ i := fun h =>
    (P.O.mem_marks w i).mp hi (by rw [h])
  have hi : Set.InjOn P.O.prev ↑M := by
    intro i hi j hj
    exact P.O.unique _ _ (hn i hi) (hn j hj)
  let f := P.wireLoss s C w
  calc
    M.card = ∑ _ ∈ M, (1:ℕ) := by simp
    _ ≤ ∑ i ∈ M, (f (P.O.prev i,true) + f (i,false)) := by
      exact sum_le_sum (fun i h => P.wire_error s C hs w (P.O.consecutive (hn i h))
        ((P.O.mem_marks w i).mp h).symm)
    _ = (∑ i ∈ M.image P.O.prev, f (i,true)) + ∑ i ∈ M, f (i,false) := by
      rw [sum_image hi,sum_add_distrib]
    _ ≤ (∑ i, f (i,true)) + ∑ i, f (i,false) := by
      exact Nat.add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp))
    _ = ∑ a, f a := by rw [Fintype.sum_prod_type]; simp [sum_add_distrib,add_comm]

variable [Fintype J]

lemma flags_le (w : Cube E) :
    (P.G.flags b w).card ≤ ∑ a, P.rowLoss s C w a := by
  let f := P.rowLoss s C w
  calc
    (P.G.flags b w).card = ∑ _ ∈ P.G.flags b w, (1:ℕ) := by simp
    _ ≤ ∑ j ∈ P.G.flags b w, ∑ c, f (P.atRow j c) :=
      sum_le_sum (fun j hj => P.row_error s C hs w j ((P.G.mem_flags b w j).mp hj))
    _ ≤ ∑ j, ∑ c, f (P.atRow j c) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = ∑ a, f a := by
      rw [← P.face.symm.sum_comp f,Fintype.sum_prod_type]

theorem decode (hp : 0 < p) :
    ∃ w, 2 * Fintype.card (Town E p) + P.G.score P.O b w ≤
      C.twiceCost (P.price p s) := by
  obtain ⟨w,hw⟩ := P.read_all s C hp
  rw [C.payment]
  exact ⟨w,Nat.add_le_add_left ((Nat.add_le_add (P.flags_le C hs w)
    (P.marks_le C hs w)).trans hw) _⟩

end Plan

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] [Fintype E] [Fintype J] {p : ℕ}
  (P : Plan J E X)

lemma shifted {t : Cube J} {u : Cube E} (hu : P.RealizesInput t u)
    (b : Cube J) (w : Cube E) :
    P.G.score P.O (fun j => b j ^^ t j) w =
      P.G.score P.O b (fun i => w i ^^ u i) := by
  have hf : P.G.flags (fun j => b j ^^ t j) w = P.G.flags b (fun i => w i ^^ u i) := by
    ext j
    rw [Cubic.mem_flags,Cubic.mem_flags,sum_xor,hu.2]
    cases b j <;> cases t j <;> cases parity (P.G.row j) w <;> decide
  have hm : P.O.marks w = P.O.marks (fun i => w i ^^ u i) := by
    ext i
    simp [hu.1 i]
  rw [Cubic.score,Cubic.score,hf,hm]

theorem costly_input {V : Type} {S : J → Finset V} (hp : 0 < p)
    {s : Side E → Bool} {b : Cube J} {y : Cube V} {u : Cube E} {r : ℕ}
    (hs : P.Signals (translate S b y) s) (hu : P.RealizesInput (evaluate S y) u)
    (hb : ∀ w, r < P.G.score P.O b w) (C : Circuit (Town E p)) :
    2 * Fintype.card (Town E p) + r < C.twiceCost (P.price p s) := by
  obtain ⟨w,hw⟩ := P.decode C hs hp
  unfold translate at hw
  rw [P.shifted hu] at hw
  exact lt_of_lt_of_le (Nat.add_lt_add_left (hb _) _) hw

end Plan

end FixedHost.Rank.Paired
