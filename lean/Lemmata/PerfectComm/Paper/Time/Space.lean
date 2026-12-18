module

public import Lemmata.PerfectComm.Paper.Time.Safe

@[expose] public section

/-! Explicit bit and memory bounds for every prefix of the command list. -/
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

theorem dispatch_safe {z : State A} {c : Command} {x : List ℕ × Tree.Leaf A (State A)}
    (prev : Safe u d j z) (limit : c.2 ≤ d) (hx : x ∈ (dispatch F J u c V z).tips) :
    Safe u d (j+1) x.2.2 := by
  unfold dispatch at hx
  split at hx
  · obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
    rw [back,Tree.tips,mem_singleton] at hw
    rw [hw]
    rw [shield_tips] at he
    exact ⟨prev.up.current,base_length he,prev.up.height,prev.up.frames⟩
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
  rw [shield_tips] at he
  refine ⟨prev.up.top.1,combine_length he,?_,fun _ m => prev.up.frames _ (List.mem_of_mem_tail m)⟩
  change z.2.2.tail.length ≤ _
  rw [List.length_tail]
  exact (Nat.sub_le ..).trans prev.up.height

theorem prefix_safe {x : List ℕ × Tree.Leaf A (State A)} (le : j ≤ (script d).length)
    (hx : x ∈ (walk F J u ((script d).take j) V (init A)).tips) : Safe u d j x.2.2 := by
  induction j generalizing x with
  | zero =>
    rw [List.take_zero,walk,Tree.tips,mem_singleton] at hx
    rw [hx]
    exact init_safe ..
  | succ j ih =>
    rw [walk_succ le] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Tree.tip_bind hx
    exact dispatch_safe (x:=z) (ih (Nat.le_of_succ_le le) hy) (command_le (List.getElem_mem le)).2 hz

def widthBound (n c u d j : ℕ) :=
  let X := c*(c+1)
  let W := n*(c+(j*rate u d+1)+1+1)
  let C := W+X+1
  let R := X+logWidth (entries u) c+1
  let F := X+(C+R+1)+1
  C+(R+j*(F+1)+1)+1

omit [Nonempty A] in
theorem Safe.width {c t : ℕ} {z : State A} (h : Safe u d j z)
    (v : Size (univ : Finset A) c) (le : j ≤ t) :
    Size z (widthBound (Fintype.card A) c u d t) := by
  let W := Fintype.card A*(c+(t*rate u d+1)+1+1)
  have size (w : A → ℝ) (hw : ∀ x, Bits (w x) (j*rate u d)) : Size w W :=
    Size.funBound v (fun x => Fits.cell
      ((hw x).mono ((Nat.mul_le_mul_right _ le).trans (Nat.le_succ _))) (Nat.succ_pos _))
  apply Size.pair (Size.pair (size _ h.current) (Size.univ v _))
  apply Size.pair (Size.pair (Size.univ v _) (Size.log v h.len))
  apply Fits.mono _ (Nat.mul_le_mul_right _ (h.height.trans le))
  apply Size.list
  intro p hp
  have B := h.frames p hp
  exact Size.pair (Size.univ v _)
    (Size.pair (Size.pair (size _ B.1) (Size.univ v _)) (Size.pair (Size.univ v _) (Size.log v B.2)))

end Call

variable {u d j : I → ℕ}

theorem Chart.storage (h : Chart s α d u) (v : Known s (fun i => (univ : Finset (α i))))
    (c : Small s a) (l : Small s j) :
    Small s (fun i => Call.widthBound (Fintype.card (α i)) (a i) (u i) (d i) (j i)) := by
  have one := Small.const s 1
  have two := Small.const s 2
  have x := c.mul (c.add one)
  have b := h.power (j:=d) (fun _ => le_rfl)
  have L := ((Small.const s (2^21)).mul h.tu).add (two.mul ((Small.const s 1024).mul h.tu))
  have rate := (b.mul (two.mul L)).add ((h.tu.mul b).add two)
  have W := v.bound.mul (((c.add ((l.mul rate).add one)).add one).add one)
  have C := (W.add x).add one
  have R := (x.add (L.logWidth c)).add one
  have F := (x.add ((C.add R).add one)).add one
  exact (C.add ((R.add (l.mul (F.add one))).add one)).add one

end Lemmata.PerfectComm.StabGen.Time
