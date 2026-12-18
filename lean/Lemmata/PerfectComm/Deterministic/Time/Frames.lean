module

public import Lemmata.PerfectComm.Deterministic.Time.Walk

@[expose] public section

/-! Arithmetic and storage bounds for the traversal stack. A call may
save its current weight table. The only command changing a weight before
the return is the attenuation between the two child calls. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {m i k d : ℕ}
    {G : SimpleGraph A} {V : Finset A} {μ : A → ℝ} {l : Logbook A}

def rate (m d : ℕ) := (4*2^d)*(4*m)

def init (A : Type) : State A := (Finish.white,[],[])

structure Safe (m d j : ℕ) (z : State A) : Prop where
  current : ∀ x, Bits (z.1 x) (j*rate m d)
  len : z.2.1.length ≤ 2*m
  height : z.2.2.length ≤ j
  frames : ∀ t ∈ z.2.2, (∀ x, Bits (t.2.1 x) (j*rate m d)) ∧ t.2.2.length ≤ 2*m

section
omit [Fintype A] [Codec A] [Nonempty A]
variable {z : State A} {j : ℕ}

theorem init_safe (m d : ℕ) : Safe m d 0 (init A) :=
  ⟨fun _ => Bits.one _,Nat.zero_le _,le_rfl,by simp [init]⟩

theorem Safe.saved (h : Safe m d j z) :
    (∀ x, Bits ((Time.saved z).2.1 x) (j*rate m d)) ∧ (Time.saved z).2.2.length ≤ 2*m := by
  unfold Time.saved
  cases eq : z.2.2 with
  | nil => exact ⟨h.current,Nat.zero_le _⟩
  | cons t ts => exact h.frames t (by simp [eq])

theorem Safe.up (h : Safe m d j z) : Safe m d (j+1) z := by
  have le : j*rate m d ≤ (j+1)*rate m d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨fun x => (h.current x).mono le,h.len,h.height.trans (Nat.le_succ _),
    fun t m => ⟨fun x => ((h.frames t m).1 x).mono le,(h.frames t m).2⟩⟩

theorem Safe.enter (h : Safe m d j z) (V : Finset A) : Safe m d (j+1) (Time.enter V z) := by
  refine ⟨h.up.current,Nat.zero_le _,Nat.succ_le_succ h.height,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | old
  · exact ⟨h.up.current,Nat.zero_le _⟩
  · exact h.up.frames _ old

theorem Safe.middle (h : Safe m d j z) (le : i ≤ d) : Safe m d (j+1) (Time.middle i z) := by
  refine ⟨?_,Nat.zero_le _,?_,?_⟩
  · intro x
    have size : freq z.2.1 x ≤ 4*m := by
      have l := (hits_le z.2.1 true x).trans h.len
      have r := (hits_le z.2.1 false x).trans h.len
      unfold freq
      omega
    rw [Nat.succ_mul]
    exact ((h.saved.1 x).damp _).mono (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) size) _)
  · apply Nat.succ_le_succ
    rw [List.length_tail]
    exact (Nat.sub_le ..).trans h.height
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | old
    · exact ⟨h.up.saved.1,h.len⟩
    · exact h.up.frames _ (List.mem_of_mem_tail old)

end

theorem merge_length {t : Saved A} {x : List ℕ × Tree.Leaf A (Logbook A)}
    (hx : x ∈ (merge G m i t V l).tips) : x.2.2.length ≤ 2*m := by
  unfold merge at hx
  split at hx
  · exact (both_length _ _ _ _ _ hx).le
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact Nat.zero_le _

theorem dispatch_safe {z : State A} {c : Command} {x : List ℕ × Tree.Leaf A (State A)}
    {j h : ℕ} (prev : Safe m d j z) (limit : c.2 ≤ d)
    (hx : x ∈ (dispatch G h m c V z).tips) : Safe m d (j+1) x.2.2 := by
  unfold dispatch at hx
  split at hx
  · obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
    rw [back,Tree.tips,mem_singleton] at hw
    rw [hw]
    exact ⟨prev.up.current,(base_length _ _ _ _ _ _ he).trans (by omega),
      prev.up.height,prev.up.frames⟩
  split at hx
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact prev.enter V
  split at hx
  · rw [Tree.tips,mem_singleton] at hx
    rw [hx]
    exact prev.middle limit
  obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
  rw [back,Tree.tips,mem_singleton] at hw
  rw [hw]
  refine ⟨prev.up.saved.1,merge_length he,?_,fun _ m => prev.up.frames _ (List.mem_of_mem_tail m)⟩
  change z.2.2.tail.length ≤ _
  rw [List.length_tail]
  exact (Nat.sub_le ..).trans prev.up.height

theorem prefix_safe {h j : ℕ} {x : List ℕ × Tree.Leaf A (State A)} (le : j ≤ (script d).length)
    (hx : x ∈ (walk G h m ((script d).take j) V (init A)).tips) : Safe m d j x.2.2 := by
  induction j generalizing x with
  | zero =>
    rw [List.take_zero,walk,Tree.tips,mem_singleton] at hx
    rw [hx]
    exact init_safe ..
  | succ j ih =>
    rw [walk_succ le] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Tree.tip_bind hx
    exact dispatch_safe (x:=z) (ih (Nat.le_of_succ_le le) hy) (command_le (List.getElem_mem le)).2 hz

def stateWidth (n c m d j : ℕ) :=
  let W := n*(c+(j*rate m d+1)+1+1)
  let L := logWidth (2*m) c
  let F := c*(c+1)+(W+L+1)+1
  W+(L+j*(F+1)+1)+1

omit [Nonempty A] in
theorem Safe.width {c j t : ℕ} {z : State A} (h : Safe m d j z)
    (v : Size (univ : Finset A) c) (le : j ≤ t) :
    Size z (stateWidth (Fintype.card A) c m d t) := by
  let W := Fintype.card A*(c+(t*rate m d+1)+1+1)
  have size (w : A → ℝ) (hw : ∀ x, Bits (w x) (j*rate m d)) : Size w W :=
    Size.funBound v (fun x => Fits.cell
      ((hw x).mono ((Nat.mul_le_mul_right _ le).trans (Nat.le_succ _))) (Nat.succ_pos _))
  apply Size.pair (size _ h.current)
  apply Size.pair (Size.log v h.len)
  apply Fits.mono _ (Nat.mul_le_mul_right _ (h.height.trans le))
  apply Size.list
  intro u hu
  have B := h.frames u hu
  exact Size.pair (Size.univ v _) (Size.pair (size _ B.1) (Size.log v B.2))

variable {I : Type} {s : World I} {α : I → Type} [∀ i, Fintype (α i)] [∀ i, Codec (α i)]
    {M D J C : I → ℕ}

theorem Clock.stateWidth (k : Clock s α M D) (v : Known s (fun i => (univ : Finset (α i))))
    (c : Small s C) (j : Small s J) :
    Small s (fun i => Time.stateWidth (Fintype.card (α i)) (C i) (M i) (D i) (J i)) := by
  have one := Small.const s 1
  have four := Small.const s 4
  have R := (four.mul k.factor).mul (four.mul k.tm)
  have W := v.bound.mul (((c.add ((j.mul R).add one)).add one).add one)
  have L := ((Small.const s 2).mul k.tm).logWidth c
  have F := ((c.mul (c.add one)).add ((W.add L).add one)).add one
  exact (W.add ((L.add (j.mul (F.add one))).add one)).add one

end Lemmata.PerfectComm.StabGen.Time
