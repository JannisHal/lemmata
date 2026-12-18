module

public import Lemmata.PerfectComm.Paper.Three

@[expose] public section

/-! The polynomial alternative for arbitrary real weights. A large atom
already supplies a sparse singleton. Otherwise the weighted triple
argument and the two-cycle sparse lemma apply without blowing up vertices. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {U X : Finset α} {E : ℕ}

private lemma polynomial_on_spot (free : Free G) (nn : NN w)
    (pu : 0 < Weighted.mass w U) (xu : X ⊆ U) (xm : Weighted.mass w U / 2^152 ≤ Weighted.mass w X)
    (sp : Sparse G w X (Weighted.mass w X / 1024)) (E : ℕ) :
    Hole G w U (Weighted.mass w U / 2^165) (Weighted.mass w U / 2^(5*E+1052)) ∨
    Spot G w U (Weighted.mass w U / 2^165) (Weighted.mass w U / 2^E) := by
  let q : ℝ := 1 / 2^(E+180)
  have pq : 0 < q := by unfold q; positivity
  have tiny : q ≤ 1 / 10^12 :=
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left 180 E))).trans
      (by norm_num)
  have px : 0 < Weighted.mass w X := (show 0 < Weighted.mass w U / 2^152 by positivity).trans_le xm
  have large : Weighted.mass w U / 2^165 ≤ Weighted.mass w X / 4096 := by linarith only [xm,pu]
  rcases sparse_case_sharp free.five free.seven nn px pq tiny sp with
    ⟨A,ax,B,bx,am,bm,anti⟩ | ⟨Y,yx,ym,ys⟩
  · left
    refine ⟨A,ax.trans xu,B,bx.trans xu,large.trans am,le_trans ?_ bm,anti⟩
    calc
      _ = q^5 * (Weighted.mass w U / 2^152) := by
        unfold q
        rw [show 5*E+1052 = (E+180)*5+152 by omega,pow_add,pow_mul,div_pow,one_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left xm (by positivity)
  · right
    refine ⟨Y,yx.trans xu,large.trans ym,ys.sub nn le_rfl ?_⟩
    apply (mul_le_mul_of_nonneg_left (nn.mono xu) (by positivity : 0 ≤ 5*q)).trans
    unfold q
    rw [pow_add]
    field_simp
    linarith

/-- Lemma polynomial. The degree bound is relative to the starting mass.
The proof also covers E = 0. -/
theorem polynomial (free : Free G) (nn : NN w) (pu : 0 < Weighted.mass w U) (E : ℕ) :
    ∃ f, Hole (color G f) w U (Weighted.mass w U / 2^165) (Weighted.mass w U / 2^(5*E+1052)) ∨
      Spot (color G f) w U (Weighted.mass w U / 2^165) (Weighted.mass w U / 2^E) := by
  by_cases atom : ∀ x ∈ U, w x ≤ (1/2^50)^3 * Weighted.mass w U
  · obtain ⟨f,out⟩ := weighted_three free.five nn pu
      (by positivity : 0 < (1:ℝ)/2^16) le_rfl
      (by norm_num : (1:ℝ)/2^50 = (1/2^16)^3 / 4)
      (by norm_num : (1:ℝ)/2^152 = (1/2^50)^3 / 4) atom
    refine ⟨f,?_⟩
    rcases out with ⟨A,au,B,bu,am,bm,anti⟩ | ⟨X,xu,xm,sp⟩
    · have h : Weighted.mass w U / 2^(5*E+1052) ≤ Weighted.mass w U / 2^165 :=
        div_le_div_of_nonneg_left pu.le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      exact .inl ⟨A,au,B,bu,by linarith only [am,pu],h.trans (by linarith only [bm,pu]),anti⟩
    · have ff : Free (color G f) := by cases f; exact free.compl; exact free
      exact polynomial_on_spot ff nn pu xu (by linarith only [xm])
        (sp.sub nn le_rfl (by linarith)) E
  · push Not at atom
    obtain ⟨x,hx,big⟩ := atom
    refine ⟨true,.inr ⟨{x},singleton_subset_iff.mpr hx,?_,?_⟩⟩
    · rw [show Weighted.mass w {x} = w x from sum_singleton _ _]
      linarith only [pu,big]
    · intro y hy
      obtain rfl := mem_singleton.mp hy
      have empty : nbr (color G true) {y} y = ∅ := by
        ext u; simp; rintro rfl; exact G.irrefl
      rw [deg,empty,Weighted.mass,sum_empty]
      positivity

end Lemmata.PerfectComm.Paper
