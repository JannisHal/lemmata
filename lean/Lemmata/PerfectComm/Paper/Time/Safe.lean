module

public import Lemmata.PerfectComm.Paper.Time.Flow
public import Lemmata.PerfectComm.Paper.Time.Step

@[expose] public section

/-! The stack stores only bounded-length reports and dyadic weights. At each modified weight the larger of two dyadics is kept. -/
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

namespace Call
open Paper (width sparsity)
open Paper.Schedule (progress)
variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {F : SimpleGraph A}
  {i j k J u d : ℕ} {V : Finset A} {w : A → ℝ}

def entries (u : ℕ) := 2^21*u + 2*listSize u
def rate (u d : ℕ) := 2^d*(2*entries u) + (u*2^d+2)

structure Safe (u d j : ℕ) (z : State A) : Prop where
  current : ∀ x, Bits (z.1.1 x) (j*rate u d)
  len : z.2.1.2.length ≤ entries u
  height : z.2.2.length ≤ j
  frames : ∀ p ∈ z.2.2, (∀ x, Bits (p.2.1.1 x) (j*rate u d)) ∧ p.2.2.2.length ≤ entries u

section
omit [Fintype A] [Codec A] [Nonempty A]
variable {z : State A}

theorem init_safe (u d : ℕ) : Safe u d 0 (init A) :=
  ⟨fun _ => Bits.one _,Nat.zero_le _,le_rfl,by simp [init]⟩

theorem Safe.top (h : Safe u d j z) :
    (∀ x, Bits ((Call.top z).2.1.1 x) (j*rate u d)) ∧
      (Call.top z).2.2.2.length ≤ entries u := by
  unfold Call.top
  cases eq : z.2.2 with
  | nil => exact ⟨h.current,Nat.zero_le _⟩
  | cons p ps => exact h.frames p (by simp [eq])

theorem Safe.up (h : Safe u d j z) : Safe u d (j+1) z := by
  have le : j*rate u d ≤ (j+1)*rate u d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨fun x => (h.current x).mono le,h.len,h.height.trans (Nat.le_succ _),
    fun p m => ⟨fun x => ((h.frames p m).1 x).mono le,(h.frames p m).2⟩⟩

theorem Safe.enter (h : Safe u d j z) (V : Finset A) : Safe u d (j+1) (Call.enter V z) := by
  refine ⟨h.up.current,Nat.zero_le _,Nat.succ_le_succ h.height,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | old
  · exact ⟨h.up.current,Nat.zero_le _⟩
  · exact h.up.frames _ old

lemma growth (u i : ℕ) : progress u i ≤ u*2^i := by
  induction i with
  | zero => simp [progress]
  | succ i ih =>
    rw [progress,pow_succ,← mul_assoc]
    exact (Nat.sub_le ..).trans ((Nat.mul_le_mul_left 2 ih).trans_eq (mul_comm ..))

theorem Safe.middle (h : Safe u d j z) (le : i ≤ d) : Safe u d (j+1) (Call.middle u i z) := by
  refine ⟨?_,Nat.zero_le _,?_,?_⟩
  · intro x
    have size : freq z.2.1.2 x ≤ 2*entries u := by
      have l := (hits_le z.2.1.2 true x).trans h.len
      have r := (hits_le z.2.1.2 false x).trans h.len
      unfold freq
      omega
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
    dsimp only [Call.middle,change]
    split
    · rw [Nat.succ_mul,Paper.weight,max_def]
      split
      · exact ((h.top.1 x).damp _).mono (Nat.add_le_add_left
          ((Nat.add_le_add_right ((growth _ _).trans (Nat.mul_le_mul_left _ p)) _).trans
            (Nat.le_add_left _ _)) _)
      · exact ((h.top.1 x).damp _).mono (Nat.add_le_add_left
          ((Nat.mul_le_mul p size).trans (Nat.le_add_right _ _)) _)
    · exact h.up.top.1 x
  · apply Nat.succ_le_succ
    rw [List.length_tail]
    exact (Nat.sub_le ..).trans h.height
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | old
    · exact ⟨h.up.top.1,h.len⟩
    · exact h.up.frames _ (List.mem_of_mem_tail old)

end

omit [Nonempty A] in
lemma base_length {x : List ℕ × Tree.Leaf A (Answer A)}
    (hx : x ∈ (Paper.Base.build F u V w).tips) :
    x.2.2.2.length ≤ entries u := by
  unfold Paper.Base.build at hx
  split at hx
  · rw [First.eq] at hx
    obtain ⟨a,ha,y,hy,rfl⟩ := Tree.tip_bind hx
    rw [First.endStep,Tree.tips,mem_singleton] at hy
    rw [hy]
    have b := First.length _ _ _ _ _ _ _ _ ha
    simpa [Tree.shift,clip] using b.trans (show List.length ([] : Logbook A) + 2^21*u ≤ entries u
      by simp [entries])
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]; exact Nat.zero_le _

lemma run_length {p : Plan} {l : Logbook A} {x : List ℕ × Tree.Leaf A (Logbook A)}
    (hx : x ∈ (Det.run p F V w l).tips) : x.2.2.length = 2*p.cfg.m := by
  unfold Det.run at hx
  obtain ⟨a,ha,y,hy,rfl⟩ := Tree.tip_bind hx
  rw [Tree.tips,mem_singleton] at hy
  rw [hy]
  exact joint_length _ _ _ _ _ _ _ _ _ _ ha

lemma combine_length {p : Frame A} {r : Answer A} {x : List ℕ × Tree.Leaf A (Answer A)}
    (hx : x ∈ (combine F J u i p V r).tips) : x.2.2.2.length ≤ entries u := by
  unfold combine amend at hx
  dsimp only at hx
  split at hx
  · rw [protect_eq] at hx
    obtain ⟨a,ha,y,hy,rfl⟩ := Tree.tip_bind hx
    rw [shield_tips] at ha
    rw [Tree.tips,mem_singleton] at hy
    rw [hy]
    simp only [Tree.shift,clip,List.length_map,run_length ha]
    exact Nat.le_add_left _ _
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]; exact Nat.zero_le _

end Call

end Lemmata.PerfectComm.StabGen.Time
