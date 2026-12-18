module

public import Lemmata.PerfectComm.Deterministic.Sharp.Walk

@[expose] public section

/-! The numerical recursion uses the same storage bound as the
unclipped one. Each update only reduces a denominator exponent. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time.Precise
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open StabGen.Sharp

variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {H m i d : ℕ}
    {G : SimpleGraph A} {V : Finset A} {μ : A → ℝ} {l : Logbook A}

omit [Fintype A] [Codec A] [Nonempty A] in
theorem middle_safe {j : ℕ} {z : State A} (h : Safe m d j z) (le : i ≤ d) :
    Safe m d (j+1) (middle H i z) := by
  refine ⟨?_,Nat.zero_le _,?_,?_⟩
  · intro x
    have size : freq z.2.1 x ≤ 4*m := (freq_len ..).trans (h.len.trans (by omega))
    rw [Nat.succ_mul]
    apply ((h.saved.1 x).damp _).mono
    apply Nat.add_le_add_left
    apply (min_le_left ..).trans
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) le).trans
      (Nat.le_mul_of_pos_left _ (by decide))) size
  · rw [middle,List.length_cons,List.length_tail]
    exact Nat.succ_le_succ ((Nat.sub_le ..).trans h.height)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | old
    · exact ⟨h.up.saved.1,h.len⟩
    · exact h.up.frames _ (List.mem_of_mem_tail old)

theorem merge_length {t : Saved A} {x : List ℕ × Tree.Leaf A (Logbook A)}
    (hx : x ∈ (merge G H i t V l).tips) : x.2.2.length ≤ 2*Level.width H := by
  unfold merge at hx
  split at hx
  · exact (both_length _ _ _ _ _ hx).le
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact Nat.zero_le _

theorem dispatch_safe {z : State A} {c : Command} {x : List ℕ × Tree.Leaf A (State A)}
    {j : ℕ} (prev : Safe (Level.width H) d j z) (limit : c.2 ≤ d)
    (hx : x ∈ (dispatch G H c V z).tips) : Safe (Level.width H) d (j+1) x.2.2 := by
  unfold dispatch at hx
  split at hx
  · obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
    rw [back,Tree.tips,mem_singleton] at hw
    rw [hw]
    exact ⟨prev.up.current,(seed_length _ _ _ _ _ _ _ (by simp) he).trans (by omega),
      prev.up.height,prev.up.frames⟩
  split at hx
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact prev.enter V
  split at hx
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact middle_safe prev limit
  obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
  rw [back,Tree.tips,mem_singleton] at hw
  rw [hw]
  refine ⟨prev.up.saved.1,merge_length he,?_,fun _ m => prev.up.frames _ (List.mem_of_mem_tail m)⟩
  change z.2.2.tail.length ≤ _
  rw [List.length_tail]
  exact (Nat.sub_le ..).trans prev.up.height

theorem prefix_safe {j : ℕ} {x : List ℕ × Tree.Leaf A (State A)} (le : j ≤ (script d).length)
    (hx : x ∈ (walk G H ((script d).take j) V (init A)).tips) : Safe (Level.width H) d j x.2.2 := by
  induction j generalizing x with
  | zero =>
    rw [List.take_zero,walk,Tree.tips,mem_singleton] at hx
    rw [hx]
    exact init_safe ..
  | succ j ih =>
    rw [walk_succ le] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Tree.tip_bind hx
    exact dispatch_safe (x:=z) (ih (Nat.le_of_succ_le le) hy) (command_le (List.getElem_mem le)).2 hz

end Lemmata.PerfectComm.StabGen.Time.Precise
