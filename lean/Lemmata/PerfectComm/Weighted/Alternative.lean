module

public import Lemmata.PerfectComm.Weighted.Rodl
public import Lemmata.PerfectComm.Weighted.Shadows
public import Lemmata.PerfectComm.Weighted.Triangles

/-! The weighted alternative. All constants are uniform in the order,
the weights, the graph and the choice of the candidate set. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {U V : Finset α} {q r ρ : ℝ}

/-- The sparse alternative with the constants in the paper. Neither the
complementary seven-cycle exclusion nor an atom bound is needed. -/
theorem sparse_case_sharp (five : No5 G) (seven : No7 G) (nn : NN w) (pw : 0 < mass w V)
    (pq : 0 < q) (tiny : q ≤ (1:ℝ)/10^12)
    (sp : Sparse G w V (mass w V / 1024)) :
    Hole G w V (mass w V / 4096) (q^5 * mass w V) ∨
    Spot G w V (mass w V / 4096) (5*q*mass w V) := by
  by_cases cut : Hole G w V (mass w V / 4096) (q^5 * mass w V)
  · exact .inl cut
  right
  by_cases atom : ∀ x ∈ V, w x ≤ 4*(mass w V / 4096)
  · have p : Scene G w V q (mass w V) (mass w V / 4096) :=
      ⟨nn,rfl,by ring,pw,pq,tiny,atom,sp.sub nn le_rfl (by linarith),cut⟩
    by_cases good : Robust G w V (q^5 * mass w V)
    · exact robust_spot_of_cycles five seven p good
    · exact few_spot p good
  · push Not at atom
    obtain ⟨x,hx,high⟩ := atom
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,?_⟩
    · rw [show mass w {x} = w x from sum_singleton _ _]
      linarith
    intro y hy
    have eq := mem_singleton.mp hy
    subst y
    have he : nbr G {x} x = ∅ := by ext y; simp; rintro rfl; exact G.irrefl
    rw [deg,he,mass,sum_empty]
    positivity

private theorem sparse_case (free : Free G) (nn : NN w) (pw : 0 < mass w V)
    (pq : 0 < q) (tiny : q ≤ (1:ℝ)/10^12)
    (sp : Sparse G w V (mass w V / 10^9)) :
    Hole G w V (mass w V / 10^10) (q^5 * mass w V) ∨
    Spot G w V (mass w V / 10^10) (5*q*mass w V) := by
  rcases sparse_case_sharp free.five free.seven nn pw pq tiny
      (sp.sub nn le_rfl (show mass w V / 10^9 ≤ mass w V / 1024 by linarith)) with
    ⟨A,av,B,bv,am,bm,anti⟩ | ⟨X,xv,xm,xs⟩
  · exact .inl ⟨A,av,B,bv,by linarith,bm,anti⟩
  · exact .inr ⟨X,xv,by linarith,xs⟩

def color (G : SimpleGraph α) (b : Bool) := if b then G else Gᶜ

/-- The first side is always the side of guaranteed constant mass. -/
def Alternative (G : SimpleGraph α) (c : ℝ) :=
  ∀ (w : α → ℝ) (U : Finset α) (r : ℝ), NN w → 0 < mass w U → 1 ≤ r →
    ∃ b, Hole (color G b) w U (c * mass w U) (c * mass w U / r^5) ∨
         Spot (color G b) w U (c * mass w U) (mass w U / r)

private lemma scale_case (free : Free G) (nn : NN w) (pu : 0 < mass w U)
    (hρ : 0 < ρ) (vu : V ⊆ U) (vm : ρ * mass w U ≤ mass w V)
    (hr : 1 ≤ r) (sp : Sparse G w V (mass w V / 10^9)) :
    Hole G w U (ρ/10^60 * mass w U) (ρ/10^60 * mass w U / r^5) ∨
    Spot G w U (ρ/10^60 * mass w U) (mass w U/r) := by
  have pr : 0 < r := by linarith
  let t : ℝ := 1 / (10^12*r)
  have pt : 0 < t := by unfold t; positivity
  have tiny : t ≤ 1/10^12 := by
    unfold t
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have pv := lt_of_lt_of_le (mul_pos hρ pu) vm
  have large : ρ/10^60 * mass w U ≤ mass w V / 10^10 := by
    linarith only [vm,pv]
  rcases sparse_case free nn pv pt tiny sp with ⟨A,av,B,bv,al,bl,anti⟩ | ⟨D,dv,dl,lo⟩
  · left
    refine ⟨A,av.trans vu,B,bv.trans vu,large.trans al,le_trans ?_ bl,anti⟩
    calc
      _ = t^5 * (ρ * mass w U) := by
        unfold t
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left vm (by positivity)
  · right
    refine ⟨D,dv.trans vu,large.trans dl,lo.sub nn le_rfl ?_⟩
    unfold t
    field_simp
    linarith [nn.mono vu]

theorem weighted_alternative :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ {α : Type} {G : SimpleGraph α}, Free G → Alternative G c := by
  obtain ⟨ρ,hρ,small,go⟩ := rodl
  refine ⟨ρ/10^60,by positivity,by linarith,?_⟩
  intro α G free w U r nn pu hr
  obtain ⟨V,vu,vm,red | blue⟩ := go G w U free.five nn pu
  · exact ⟨true,scale_case free nn pu hρ vu vm hr red⟩
  · exact ⟨false,scale_case free.compl nn pu hρ vu vm hr blue⟩

end Lemmata.PerfectComm.Weighted
