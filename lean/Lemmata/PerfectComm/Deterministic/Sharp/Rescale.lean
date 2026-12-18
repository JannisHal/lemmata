module

public import Lemmata.PerfectComm.Deterministic.Sharp.Alternative

@[expose] public section

/-! Scale a working measure on the active set to total mass 2^23.
Each of the two kinds of cut is then carried out in the original
measure. Vertices of zero weight cause no division by zero. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

def normalize (w : α → ℝ) (V : Finset α) (x : α) : ℝ :=
  if x ∈ V then w x * total / Weighted.mass w V else 0

def slow : ℝ := 1 - 1 / total
def fast : ℝ := 41 / 42

theorem slow_pos : 0 ≤ slow := by norm_num [slow,total]
theorem fast_pos : 0 ≤ fast := by norm_num [fast]
theorem fast_le : fast ≤ slow := by norm_num [slow,fast,total]

section
omit [Fintype α]
theorem norm_nn (nn : NN w) (V : Finset α) : NN (normalize w V) := by
  intro x
  unfold normalize
  split
  · exact div_nonneg (mul_nonneg (nn x) (by norm_num [total])) (nn.pos V)
  · exact le_rfl

theorem norm_mass (w : α → ℝ) (V X : Finset α) :
    Weighted.mass (normalize w V) X = Weighted.mass w (X ∩ V) * total / Weighted.mass w V := by
  simp only [Weighted.mass,normalize,sum_ite_mem,sum_div,sum_mul]

theorem norm_full (p : 0 < Weighted.mass w V) : Weighted.mass (normalize w V) V = 8388608 := by
  rw [norm_mass,inter_self,total]
  field_simp

theorem norm_bound (nn : NN w) (p : 0 < Weighted.mass w V) (X : Finset α) :
    Weighted.mass (normalize w V) X ≤ 8388608 := by
  rw [norm_mass,total,div_le_iff₀ p,mul_comm (8388608:ℝ)]
  exact mul_le_mul_of_nonneg_right (nn.mono inter_subset_right) (by norm_num)

theorem norm_gain (p : 0 < Weighted.mass w V) (h : a ≤ Weighted.mass (normalize w V) X) :
    a * Weighted.mass w V / total ≤ Weighted.mass w (X ∩ V) := by
  rw [div_le_iff₀ (by norm_num [total] : 0 < total)]
  rw [norm_mass,le_div_iff₀ p] at h
  exact h

theorem pair_gain (p : 0 < Weighted.mass w V) (h : 1 ≤ Weighted.mass (normalize w V) X) :
    Weighted.mass w (V \ X) ≤ Weighted.mass w V * slow := by
  have large := norm_gain p h
  have eq : Weighted.mass w (V \ X) + Weighted.mass w (X ∩ V) = Weighted.mass w V := by
    have u : V \ X = V \ (X ∩ V) := by ext; simp
    rw [u]
    exact sum_sdiff inter_subset_right
  unfold slow total at *
  linarith only [eq,large]

theorem norm_sparse (nn : NN w) (p : 0 < Weighted.mass w V)
    (sp : Sparse F (normalize w V) X a) :
    Sparse F w (X ∩ V) (a * Weighted.mass w V / total) := by
  intro x hx
  let T := nbr F (X ∩ V) x
  have inside : T ⊆ V := (nbr_sub ..).trans inter_subset_right
  have le : Weighted.mass (normalize w V) T ≤ a :=
    ((norm_nn nn V).dmono F inter_subset_left x).trans (sp x (mem_inter.mp hx).1)
  rw [norm_mass,inter_eq_left.mpr inside,div_le_iff₀ p] at le
  exact (le_div_iff₀ (by norm_num [total] : 0 < total)).mpr le

theorem usable (nn : NN w) (p : 0 < Weighted.mass w V) (s : Spot F (normalize w V) X) :
    ∃ r : ℝ, 0 ≤ r ∧ Sparse F w (X ∩ V) r ∧
      Weighted.mass w V / 21 + 12*r + 24*(Weighted.mass w V / total) ≤ Weighted.mass w (X ∩ V) := by
  rcases s with ⟨large,sp⟩|⟨large,sp⟩
  · refine ⟨_,by unfold total; positivity,norm_sparse nn p sp,?_⟩
    apply le_trans _ (norm_gain p large)
    unfold total
    linarith only [p]
  · refine ⟨_,by unfold total; positivity,norm_sparse nn p sp,?_⟩
    apply le_trans _ (norm_gain p large)
    unfold total
    linarith only [p]

theorem pack_cost (nn : NN w) (pq : 0 < b) (pa : 0 ≤ a)
    (sp : Sparse F w X a) (pc : Pack (Piece F w X b) 12 Y) :
    Weighted.mass w (Y ∩ hot F w X b) ≤ 24*b + 12*a := by
  obtain ⟨D,dx,size,miss⟩ := High.stars nn pq pc
  have stars := mass_shadow nn (D:=D) (fun v hv => sp v (dx hv))
  have small : Weighted.mass w (shadow F X D) ≤ 12*a :=
    stars.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) pa)
  exact (nn.diff _ _).trans (add_le_add miss small)

theorem sparsify_gain (nn : NN w) (p : 0 < Weighted.mass w V)
    (sp : Spot F (normalize w V) X) (pq : 0 < b) (small : b ≤ Weighted.mass w V / total)
    (pc : Pack (Piece F w (X ∩ V) b) 12 Y) (uv : U ⊆ V)
    (hit : ∀ x ∈ U, x ∈ hot F w (X ∩ V) b → x ∈ Y) (f : Bool) :
    Weighted.mass (damp w 1 [(f,High.cold F w (X ∩ V) b)]) U ≤ Weighted.mass w V * fast := by
  obtain ⟨r,pr,sparse,low⟩ := usable nn p sp
  let T := X ∩ V
  let C := High.cold F w T b
  let D := damp w 1 [(f,C)]
  let H := hot F w T b
  let R := Y ∩ H
  have sub : T ⊆ V := inter_subset_right
  have cover : U ⊆ (V \ T) ∪ (C ∪ R) := by
    intro x hx
    by_cases xt : x ∈ T
    · by_cases hi : x ∈ H
      · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_inter.mpr ⟨hit x hx hi,hi⟩))))
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_sdiff.mpr ⟨xt,hi⟩))))
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨uv hx,xt⟩))
  have cold : Weighted.mass D C ≤ Weighted.mass w C / 2 := by
    have eq := damp_half w [] f (le_refl C)
    rw [damp_nil] at eq
    exact eq.le.trans_eq (by ring)
  have both : Weighted.mass w C + Weighted.mass w R ≤ Weighted.mass w T := by
    have ht : H ⊆ T := hot_sub ..
    have bound := nn.mono (show R ⊆ H from inter_subset_right)
    have eq : Weighted.mass w C + Weighted.mass w H = Weighted.mass w T := sum_sdiff ht
    linarith only [bound,eq]
  have high : Weighted.mass w R ≤ 24*b+12*r := pack_cost nn pq pr sparse pc
  have rem : Weighted.mass w (V \ T) + Weighted.mass w T = Weighted.mass w V := sum_sdiff sub
  have dn : NN D := damp_nn nn _ _
  apply (dn.cover cover).trans
  apply (add_le_add (damp_total nn 1 _ _) ((dn.join ..).trans
    (add_le_add cold (damp_total nn 1 _ _)))).trans
  unfold fast
  change Weighted.mass w V / 21 + 12*r + 24*(Weighted.mass w V / total) ≤ Weighted.mass w T at low
  linarith only [rem,both,high,small,low]

end
end Lemmata.PerfectComm.StabGen.Sharp
