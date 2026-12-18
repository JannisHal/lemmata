module

public import Lemmata.PerfectComm.Paper.Floors
public import Lemmata.PerfectComm.Paper.Index
public import Lemmata.PerfectComm.Paper.Budget

@[expose] public section

/-! Progress in a level-zero iteration, measured after applying the weight floor. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Base
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect)
variable {α : Type} {G F : SimpleGraph α} {U T V Y X B : Finset α}
  {w z : α → ℝ} {e u : ℕ} {l : Logbook α} {f : Bool}

def pair (V : Finset α) (f : Bool) (X Y : Finset α) :=
  Tree.send V f (univ : Finset Bool) fun b => if b then X else Y

lemma pair_gain (sub : X ⊆ U) (low : Weighted.mass w U / 2^21 ≤ Weighted.mass w X) :
    Weighted.mass w (U \ X) ≤ Weighted.mass w U * slow := by
  have eq : Weighted.mass w (U \ X) + Weighted.mass w X = Weighted.mass w U := sum_sdiff sub
  unfold slow
  linarith

lemma pair_ok (xu : X ⊆ U) (yu : Y ⊆ U) (bigX : Weighted.mass w U / 2^21 ≤ Weighted.mass w X)
    (bigY : Weighted.mass w U / 2^21 ≤ Weighted.mass w Y) (anti : Anti (color G f) X Y) :
    Checked G U 1 (pair U f X Y) (fun Z _ => Weighted.mass w Z ≤ Weighted.mass w U * slow) := by
  apply Checked.send (by decide) (by decide)
  · intro K cl
    by_cases ok : Disjoint K X
    · exact ⟨true,mem_univ _,ok⟩
    refine ⟨false,mem_univ _,?_⟩
    obtain ⟨x,xk,xx⟩ := not_disjoint_iff.mp ok
    apply disjoint_left.mpr
    intro y yk yy
    have ne := anti x xx y yy
    exact other ne (cl xk yk ne.ne)
  · intro b _
    cases b
    · exact pair_gain yu bigY
    · exact pair_gain xu bigX

lemma index_gain (nn : NN w) (tu : T ⊆ U) (uv : U ⊆ V)
    (cur : z = weight w 1 (u+20) l) (active : Weighted.mass w V / 2^u < Weighted.mass z U)
    (big : Weighted.mass z U / 2^8 ≤ Weighted.mass z T) (light : Weighted.mass z B ≤ 10*(Weighted.mass z T/16) +
      Weighted.mass z U / 2^20 + Weighted.mass z U / 2^21)
    (f : Bool) (q : ℝ) :
    let C := High.cold F z T q
    let A := hot F z T q
    Weighted.mass (weight w 1 (u+20) ((f,C)::l)) (U \ (A \ B)) ≤ Weighted.mass z U * fast := by
  intro C A
  have nz : NN z := by rw [cur]; exact weight_nn nn _ _ _
  have sub : A ⊆ T := hot_sub ..
  have kept : C ⊆ U \ (A \ B) := by
    intro x hx
    obtain ⟨xt,out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨tu xt,fun h => out (mem_sdiff.mp h).1⟩
  have step := weight_half nn kept l (u+20) f
  rw [← cur] at step
  have left : Weighted.mass z (U \ (A \ B)) + Weighted.mass z (A \ B) = Weighted.mass z U :=
    sum_sdiff (sdiff_subset.trans (sub.trans tu))
  have whole : Weighted.mass z C + Weighted.mass z A = Weighted.mass z T := sum_sdiff sub
  have floor : Weighted.mass w (U \ (A \ B)) / 2^(u+20) ≤ Weighted.mass z U / 2^20 := by
    rw [pow_add,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right
      (nn.mono (sdiff_subset.trans uv)) (by positivity)).trans active.le) (by positivity)
  unfold fast
  linarith only [step,left,whole,nz.diff A B,nz.pos (A \ B),big,light,floor]

lemma small_atoms {q : ℝ} (pq : 0 < q) (pu : 0 < Weighted.mass z U)
    (cond : T.card = 1 ∨ ∀ x ∈ T, z x < Weighted.mass z U / 2^21) :
    largest z (hot F z T q) ≤ Weighted.mass z U / 2^21 := by
  apply largest_bound (by positivity)
  intro x hx
  obtain ⟨xt,high⟩ := mem_filter.mp hx
  rcases cond with eq | le
  · exact (high.not_ge (singleton_sparse F z pq eq.le x xt)).elim
  · exact (le x xt).le

lemma index_ok [Fintype α] [StabGen.Labels α] (pg : Perfect G) (nn : NN w) (tu : T ⊆ U) (uv : U ⊆ V)
    (cur : z = weight w 1 (u+20) l) (active : Weighted.mass w V / 2^u < Weighted.mass z U)
    (big : Weighted.mass z U / 2^8 ≤ Weighted.mass z T) (sp : Sparse (color G f) z T (Weighted.mass z T / 16))
    (cond : T.card = 1 ∨ ∀ x ∈ T, z x < Weighted.mass z U / 2^21) (e : ℕ) :
    let q := Weighted.mass z U / 2^(e+(u+20))
    let C := High.cold (color G f) z T q
    Sparse (color G f) w C (Weighted.mass w V / 2^e) ∧
    Checked G U (H (e+(u+20)) 20)
      (Index.query (color G f) f U T z (Weighted.mass z U) (e+(u+20)) 20)
      (fun Z _ => Weighted.mass (weight w 1 (u+20) ((f,C)::l)) Z ≤ Weighted.mass z U * fast) := by
  intro q C
  have nz : NN z := cur.symm ▸ weight_nn nn 1 (u+20) l
  have pu := (div_nonneg (nn.pos V) (by positivity)).trans_lt active
  have pq : 0 < q := by unfold q; positivity
  constructor
  · have cap : Weighted.mass z U ≤ Weighted.mass w V := by rw [cur]; exact (weight_upper nn ..).trans (nn.mono uv)
    have low : Sparse (color G f) z C q := High.cold_sparse nz _ _ _
    unfold q at low
    rw [cur] at low cap
    apply sparse_original low
    rw [pow_add,div_div]
    exact div_le_div_of_nonneg_right cap (by positivity)
  · apply (Index.query_ok pg nz pu (nz.mono tu) (e+(u+20)) (by decide : 1 ≤ 20) f U).mono le_rfl
    rintro _ _ B ⟨entry,rfl⟩
    apply index_gain nn tu uv cur active big _ f q
    have gamma := small_atoms (F:=color G f) pq pu cond
    have le : 2 * (Weighted.mass z U / 2^20) ≤ Weighted.mass z T / 16 := by linarith
    have cost := (Index.entry_mass nz sp (by have := nz.pos T; positivity) le entry).2
    exact cost.trans (add_le_add le_rfl gamma)

end Lemmata.PerfectComm.Paper.Base
