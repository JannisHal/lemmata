module

public import Lemmata.PerfectComm.Deterministic.Binary.Atoms

@[expose] public section

/-! The rational counter bounds the bit widths of intermediate tapes,
including all intermediate loop states, even on unstructured inputs. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits Prog Execution fee fee_ge maximumWork steps)
variable {e x : Tape} {j n : ℕ}

theorem right_fits (h : Fits x.read n) : Fits x.right.read n := by
  rw [Tape.read_right,Time.Word.right]
  have sub : (x.read.tail.drop ⌊Time.Word.head x.read⌋₊).Sublist x.read :=
    (List.drop_sublist ..).trans (List.tail_sublist _)
  exact ⟨sub.length_le.trans h.1,fun v m => h.2 v (sub.subset m)⟩

theorem parse_length (x : Tape) : x.parse.length ≤ x.width := by
  have b (n : ℕ) (u : Tape) : (Tape.parseN n u).length ≤ n := by
    induction n generalizing u with
    | zero => simp [Tape.parseN]
    | succ n ih =>
      cases u with
      | nil => simp [Tape.parseN]
      | cons h t => exact Nat.succ_le_succ (ih (Tape.right (h::t)))
  exact (b _ x).trans (by simpa [Tape.read] using (Tape.fits_width x).1)

theorem maximum_ge {r : Execution} {L : List Execution} (m : r ∈ L) :
    r.2 ≤ maximumWork L := by
  induction L with
  | nil => contradiction
  | cons h l ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact le_max_left ..
    · exact (ih e).trans (le_max_right ..)

theorem prior_cost {F : Tape → Execution} (le : j ≤ n) :
    (steps F e x j).2 ≤ (steps F e x n).2 := by
  induction n,le using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (le_max_left ..)

theorem step_cost {F : Tape → Execution} (le : j < n) :
    (F (Tape.pair e (Tape.pair (Tape.nat j) (steps F e x j).1))).2 ≤ (steps F e x n).2 :=
  (show _ ≤ (steps F e x (j+1)).2 from le_max_right ..).trans (prior_cost le)

theorem state_fits {F : Tape → Execution} (h : ∀ x, Fits (F x).1.read (F x).2)
    (src : Fits x.read n) (e : Tape) (j : ℕ) :
    Fits (steps F e x j).1.read (n+(steps F e x j).2) := by
  cases j with
  | zero => exact src
  | succ i =>
    exact (h _).mono ((le_max_right ..).trans (Nat.le_add_left ..))

theorem execute_fits (p : Prog) (x : Tape) :
    Fits (p.execute x).1.read (p.execute x).2 := by
  induction p generalizing x with
  | atom o =>
    exact (Tape.fits_width _).mono ((le_max_right ..).trans
      ((Nat.le_add_right ..).trans (fee_ge _)))
  | seq p q _ ih =>
    simp only [Prog.execute]
    exact (ih _).mono (by omega)
  | pair p q l r =>
    simp only [Prog.execute,Tape.read_pair]
    exact ((l x).pair (r x)).mono ((Nat.add_le_add_left (by decide : 1 ≤ 2) _).trans (fee_ge _))
  | cond p q r _ yes no =>
    simp only [Prog.execute]
    split
    · exact (yes x).mono (by omega)
    · exact (no x).mono (by omega)
  | each p ih =>
    let L := x.right.parse.map fun y => p.execute (Tape.pair x.left y)
    let v := maximumWork L
    have len : L.length ≤ x.width := by
      unfold L
      rw [List.length_map]
      exact (parse_length x.right).trans (Tape.width_le.mpr (right_fits (Tape.fits_width x)))
    change Fits (Tape.frame (L.map Prod.fst)).read (fee (x.width+v))
    rw [Tape.read_frame]
    have sm : ∀ u ∈ (L.map Prod.fst).map Tape.read, Fits u v := by
      intro u m
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      have b : w.2 ≤ v := maximum_ge hw
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hw
      exact (ih _).mono b
    apply (Fits.frame sm).mono
    rw [List.length_map,List.length_map,fee]
    have le := Nat.mul_le_mul (show L.length ≤ x.width+v+2 by omega)
      (show v+1 ≤ x.width+v+2 by omega)
    exact le.trans ((sq _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  | loop p ih =>
    simp only [Prog.execute]
    apply (state_fits ih (right_fits (right_fits (Tape.fits_width x))) _ _).mono
    exact (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (fee_ge _))

end Lemmata.PerfectComm.StabGen.Binary
