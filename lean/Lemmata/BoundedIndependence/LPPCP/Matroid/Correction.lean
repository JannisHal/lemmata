module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Concatenate
public import Lemmata.BoundedIndependence.LPPCP.WidePower

/-! A rank-preserving change of alphabet. Bijective serialization supplies
uniform projections, concatenation supplies metric separation. The inner
encoding need not be linear. Charge the nonnegative difference separately
for every block and column symbol. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP.Bases.RS
variable {F A B : Type} {h k n d : ℕ}

def loss (b : F ≃ Cube h) (u : F → Cube (64*h)) (a c : F) :=
  dist (b a) (b c) - dist (u a) (u c) / (64*h:ℕ)

lemma loss_nn (b : F ≃ Cube h) (u : F → Cube (64*h)) (hh : 0 < h) (a c : F) :
    0 ≤ loss b u a c := by
  by_cases he : a = c
  · simp [he,loss,dist_self]
  apply sub_nonneg.mpr
  apply le_trans ((div_le_one (by positivity : 0 < ((64*h : ℕ) : ℝ))).mpr (dist_le _ _))
  rw [← count_eq]; have hn : 0 < count (b a) (b c) := by
    apply card_pos.mpr
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (b.injective.ne he)
    refine ⟨i,?_⟩; simp [support,xor,hi]
  exact_mod_cast hn

lemma rowRank [Fintype F] (f : A → F → ℝ) (hf : ∀ a c, 0 ≤ f a c) (z : B → F) :
    RankLE (fun a y => f a (z y)) (Fintype.card F) := by
  classical
  refine ⟨F,inferInstance,le_rfl,⟨⟨fun i a => f a i,fun i y => if i = z y then 1 else 0,
    fun _ _ => hf _ _,fun _ _ => by split <;> norm_num,?_⟩⟩⟩
  intro x y; simp

lemma correction [Fintype F] (b : F ≃ Cube h) (u : F → Cube (64*h)) (hh : 0 < h)
    (x : A → Fin n → F) (y : B → Fin n → F) :
    RankLE (fun a c => ∑ i, loss b u (x a i) (y c i)) (n * Fintype.card F) := by
  have he := RankLE.sum univ (fun i a c => loss b u (x a i) (y c i)) (fun _ => Fintype.card F)
    (fun i _ => rowRank (fun a z => loss b u (x a i) z) (fun _ _ => loss_nn b u hh _ _) (fun c => y c i))
  simpa using he

variable [Field F] [Fintype F] {v : Fin (3*k) ↪ F} {u : F → Cube (64*h)} {η L s : ℝ}

/-- The factor on the *unnormalized* distance is `1/(64h)`. The loss is
nonnegative on every symbol pair, not merely after summing the blocks. -/
theorem change_alphabet (Q : Model v u d) (hu : Separated u) (hd : d ≤ 12*h*k)
    (hh : 0 < h) (hk : 0 < k) (b : F ≃ Cube h)
    (hr : RankLB (slack (fun x : Msg F k => join b (code v x))
        (fun y : Msg F k => join b (monicWord v y)) (η/h)) L) :
    RankLB (gap Q.M (centers (row v u)) (length h k) η) (L - (3*k*Fintype.card F : ℕ)) := by
  let E := fun y => (⟨graph (column v u y),columns Q hu hd y⟩ : Base Q.M)
  have he (x y) : (outside Q.M (centers (row v u)) x (E y):ℝ) =
      dist (row v u x) (column v u y) := graph_dist _ _
  apply LPPCP.transfer E (a := ((3*k*h : ℕ) : ℝ)) (by positivity) (b := ((3*k : ℕ):ℝ))
    (by positivity) _ (correction b u hh (code (k := k) v) (monicWord (k := k) v)) hr
  intro x y
  rw [slack,gap,he,row,column,join_dist,join_dist]
  simp only [loss,sum_sub_distrib,← sum_div,length]
  push_cast; field_simp; ring

/-- Explicit finite lower bound on *actual inequalities* for the matroid,
using only the short serialization in the signed witness. -/
theorem finite_bound (Q : Model v u d) (hu : Separated u) (hd : d ≤ 12*h*k)
    (hh : 0 < h) (hk : 0 < k) (hc : Fintype.card F = 2^h)
    (hη : 0 < η) (hη' : η ≤ 1) (hs : 512 ≤ s) (hs' : s^6 ≤ k*(η/h)^9) :
    Requires (gap Q.M (centers (row v u)) (length h k) η)
      (η/h/8 * exp (s/4096) - (3*k*Fintype.card F : ℕ) - 1) := by
  classical
  let b : F ≃ Cube h := Fintype.equivOfCardEq (by simp [hc])
  have hr : UniformTo (Law.uniform (Msg F k)) (fun x => join b (code v x)) k := by
    simpa only [zero_add,code] using uniform (k := k) v b 0
  have ht : UniformTo (Law.uniform (Msg F k)) (fun x => join b (monicWord v x)) k :=
    uniform (k := k) v b (Polynomial.X^k)
  have hηh : η / h ≤ 1 := (div_le_one (by positivity)).mpr (hη'.trans (by exact_mod_cast hh))
  have hp := Wide.separated_six hr ht (by positivity) (by positivity : 0 < η / h) hηh hs hs'
  let _ : Nonempty (Base Q.M) := ⟨Q.encode 0⟩
  exact (change_alphabet Q hu hd hh hk b hp).requires (by linarith)

end LPPCP.Bases.RS
