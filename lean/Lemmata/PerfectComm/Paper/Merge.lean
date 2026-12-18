module

public import Lemmata.PerfectComm.Paper.Rounding
public import Lemmata.PerfectComm.Paper.Reassign

@[expose] public section

/-! The merge with communication-free reassignment (Algorithm merge). -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Merge
open Finset Classical
open StabGen (Labels)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slot_total)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} [Fintype α] [StabGen.Labels α] {G : SimpleGraph α}
  {m a t r b c t' : ℕ} {run : Routine α}

def byRequests (G : SimpleGraph α) (m k e' : ℕ) : Refiner α := fun V w Y l =>
  sparsify G w (Weighted.mass w V) e' k (reassign G w Y l (Weighted.mass w V / 2^k) m) Y

theorem reduces (pg : Perfect G) (hm : 1 ≤ m) (mb : m ≤ 2^b)
    (pa : 1 ≤ a) (time : t'+a+1 ≤ 2*t) (deep : intermediate t b ≤ sparsity t' b) :
    Reduces G m a t (sparsity t b) t' (sparsity t' b)
      (2*m*H (sparsity t' b) (intermediate t b+2))
      (byRequests G m (intermediate t b) (sparsity t' b)) := by
  intro V w Y l h
  let k := intermediate t b
  let p := Weighted.mass w V / 2^k
  let L := reassign G w Y l p m
  have pre : Preliminary G w Y l p m L := reassign_ok pg h hm mb (scale t b).le
  have len : L.length = 2*m := by rw [slot_total,pre.len,pre.len,two_mul]
  have sub (f T) (ht : (f,T) ∈ L) := (pre.inside f T ht).trans h.subset
  apply (sparsify_ok pg h.nn h.pos deep pre.log sub Y).mono (by rw [len])
  intro U uy s out
  refine ⟨fun f => ((out.len f).trans (pre.len f)).le,out.log,?_⟩
  obtain ⟨E,em,meet⟩ := pre.lost
  obtain ⟨D,dm,keep⟩ := out.lost
  apply pay h pa time uy (E:=E ∪ D)
  · have cap : Weighted.mass w (E ∪ D) ≤ (2+24*(m:ℝ))*p := by
      rw [len] at dm
      push_cast at dm
      exact (h.nn.join ..).trans ((add_le_add em dm).trans_eq (by unfold p k; ring))
    exact (add_le_add le_rfl cap).trans
      (exceptions h.pos.le mb (by unfold sparsity; omega) (by unfold k intermediate; omega))
  · intro x xu outside
    obtain ⟨xe,xd⟩ := notMem_union.mp outside
    have := meet x (uy xu) xe
    have := keep x xu xd
    omega

/-- Lemma merge for arbitrary admissible parameters. The paper's recurrence
takes t' = 2t-a-1 and r' = 2r+4m². -/
theorem merge (pg : Perfect G) (hm : 1 ≤ m) (mb : m ≤ 2^b)
    (pa : 1 ≤ a) (time : t'+a+1 ≤ 2*t) (deep : intermediate t b ≤ sparsity t' b)
    (go : Stage G m a t (sparsity t b) r c run) :
    Stage G m (2*a) t' (sparsity t' b) (2*r+4*m^2)
      (2*c+2*m*H (sparsity t' b) (intermediate t b+2))
      (combine a t run (byRequests G m (intermediate t b) (sparsity t' b))) :=
  combine_ok go (reduces pg hm mb pa time deep)

end Lemmata.PerfectComm.Paper.Merge
