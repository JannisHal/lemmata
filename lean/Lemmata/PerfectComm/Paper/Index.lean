module

public import Lemmata.PerfectComm.Paper.Rooted
public import Lemmata.PerfectComm.Colored.Dual

@[expose] public section

/-! The sparsify message with an arbitrary ambient domain. The degree and mass
bounds are measured at the start of the call, even when some vertices have
already been deleted. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Index
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm (Perfect)
variable {α : Type} [Fintype α] [StabGen.Labels α] {G : SimpleGraph α} {T A V : Finset α}
  {w : α → ℝ} {W p : ℝ} {e k : ℕ} {f : Bool}

def query (F : SimpleGraph α) (f : Bool) (V T : Finset α) (w : α → ℝ) (W : ℝ) (e k : ℕ) :=
  Tree.send V f (family F w W T e k) fun B => hot F w T (W/2^e) \ B

lemma query_ok (pg : Perfect G) (nn : NN w) (pw : 0 < W) (cap : Weighted.mass w T ≤ W)
    (e : ℕ) (hk : 1 ≤ k) (f : Bool) (V : Finset α) :
    Checked G V (H e k) (query (color G f) f V T w W e k) fun U B =>
      Entry (color G f) w T (W/2^e) (W/2^k) B ∧
        U = V \ (hot (color G f) w T (W/2^e) \ B) := by
  have no := noOddHole_of_perfect (perfect_color pg f)
  exact send_cover (family_ok no nn pw cap e hk) (by unfold H; omega) le_rfl _
    (fun _ entry => ⟨entry,rfl⟩)

lemma query_mass (pg : Perfect G) (nn : NN w) (pw : 0 < W) (cap : Weighted.mass w T ≤ W)
    (sp : Sparse (color G f) w T p) (hk : 1 ≤ k) (small : W/2^e ≤ p) (prec : 2*(W/2^k) ≤ p)
    (V : Finset α) :
    Checked G V (H e k) (query (color G f) f V T w W e k) fun U B =>
      Weighted.mass w B ≤ 12*p ∧ ∀ x ∈ U, x ∈ hot (color G f) w T (W/2^e) → x ∈ B := by
  have pq : 0 < W/2^e := by positivity
  apply (query_ok pg nn pw cap e hk f V).mono le_rfl
  rintro _ _ B ⟨entry,rfl⟩
  have le := hot_atom nn sp pq small
  refine ⟨(entry_mass nn sp (pq.le.trans small) prec entry).2.trans (by linarith),?_⟩
  intro x hx h
  exact by_contra (fun bad => (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨h,bad⟩))

end Lemmata.PerfectComm.Paper.Index
