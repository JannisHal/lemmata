module

public import Lemmata.PerfectComm.Paper.Batch
public import Lemmata.PerfectComm.Paper.Polynomial

@[expose] public section

/-! Appendix C. Accounting for the eight-h occurrence cap, the factor
sixteen discount and the two different progress scales. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slot_len)
variable {α : Type} {G : SimpleGraph α} {U V X Z : Finset α}
  {l : Logbook α} {w : α → ℝ} {f : Bool} {h i m n : ℕ}

def length (h : ℕ) := 2^171*h
def E (h : ℕ) := 2^13*h+32*h
def budget (h : ℕ) := 5*E h + 1053 + 24*h
def rate : ℝ := 1 - 1/2^166
def goal (h : ℕ) (W : ℝ) := W / 2^(24*h+1)
def fresh (h : ℕ) (U : Finset α) (l : Logbook α) :=
  U.filter fun x => freq l x < 8*h

def value (w : α → ℝ) (h : ℕ) (U : Finset α) (l : Logbook α) :=
  Weighted.mass (damp w 4 l) (fresh h U l)

lemma fresh_sub (h : ℕ) (U : Finset α) (l : Logbook α) : fresh h U l ⊆ U :=
  filter_subset ..

lemma fresh_del (h : ℕ) (U X : Finset α) (l : Logbook α) :
    fresh h (U \ X) l = fresh h U l \ X := by
  ext; simp [fresh]; tauto

lemma value_le (nn : NN w) (uv : U ⊆ V) (l : Logbook α) (h : ℕ) :
    value w h U l ≤ Weighted.mass w V :=
  (damp_total nn _ _ _).trans (nn.mono ((fresh_sub ..).trans uv))

lemma start (ph : 1 ≤ h) (p : 0 ≤ Weighted.mass w V) :
    value w h V [] * rate ^ length h ≤ goal h (Weighted.mass w V) := by
  have work : rate ^ length h ≤ 1 / 2^(24*h+1) := by
    apply StabGen.shrink_pow (by norm_num)
    unfold length
    have le : 1 ≤ (h:ℝ) := by exact_mod_cast ph
    push_cast
    linarith
  have eq : fresh h V [] = V := filter_true_of_mem (fun x _ => by
    simp [freq,hits]; omega)
  rw [value,eq,damp_nil,goal,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left work p

lemma advance {u v target : ℝ} (progress : u*rate^(n+1) ≤ target) (gain : v ≤ u*rate) :
    v*rate^n ≤ target := by
  apply (mul_le_mul_of_nonneg_right gain (pow_nonneg (by norm_num [rate] : 0 ≤ rate) n)).trans
  rwa [mul_assoc,← pow_succ']

lemma original (nn : NN w) (uv : U ⊆ V) (sub : X ⊆ fresh h U l)
    (sp : Sparse G (damp w 4 l) X (value w h U l / 2^E h)) :
    Sparse G w X (Weighted.mass w V / 2^(2^13*h)) := by
  intro x hx
  have cap : Weighted.mass w (nbr G X x) / 2^(32*h) ≤ Weighted.mass (damp w 4 l) (nbr G X x) := by
    apply damp_mass nn
    intro y hy
    have low := (mem_filter.mp (sub (mem_nbr.mp hy).1)).2
    omega
  have result := (cap.trans (sp x hx)).trans
    (div_le_div_of_nonneg_right (value_le nn uv l h) (by positivity))
  rw [E,pow_add,← div_div] at result
  exact (div_le_div_iff_of_pos_right (by positivity)).mp result

lemma record_gain (nn : NN w) (sub : X ⊆ fresh h U l)
    (big : value w h U l / 2^165 ≤ Weighted.mass (damp w 4 l) X) (f : Bool) :
    value w h U ((f,X)::l) ≤ value w h U l * rate := by
  have less : fresh h U ((f,X)::l) ⊆ fresh h U l := by
    intro x hx
    obtain ⟨xu,hx⟩ := mem_filter.mp hx
    rw [freq_add] at hx
    exact mem_filter.mpr ⟨xu,by omega⟩
  have eq (x) : damp w 4 ((f,X)::l) x = damp w 4 l x -
      (if x ∈ X then damp w 4 l x * (15/16) else 0) := by
    simp only [damp,freq_add]
    by_cases h : x ∈ X
    · simp only [ite_eq_left h,mul_add,pow_add]
      field_simp
      ring
    · simp [h]
  apply ((damp_nn nn _ _).mono less).trans
  have same : (fresh h U l).filter (fun x => x ∈ X) = X := by
    ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
  have update : Weighted.mass (damp w 4 ((f,X)::l)) (fresh h U l) =
      value w h U l - Weighted.mass (damp w 4 l) X * (15/16) := by
    unfold value Weighted.mass
    simp only [eq,sum_sub_distrib,← sum_filter,same,sum_mul]
  rw [update,rate]
  have pos : 0 ≤ value w h U l := (damp_nn nn _ _).pos _
  linarith only [pos,big]

lemma delete_gain (nn : NN w) (sub : X ⊆ fresh h U l)
    (big : value w h U l / 2^165 ≤ Weighted.mass (damp w 4 l) X) :
    value w h (U \ X) l ≤ value w h U l * rate := by
  have eq : value w h (U \ X) l + Weighted.mass (damp w 4 l) X = value w h U l := by
    rw [value,fresh_del]; exact sum_sdiff sub
  have pos : 0 ≤ value w h U l := (damp_nn nn _ _).pos _
  unfold rate
  linarith only [pos,big,eq]

lemma small_step (sub : X ⊆ fresh h U l)
    (big : value w h U l / 2^(5*E h+1052) ≤ Weighted.mass (damp w 4 l) X)
    (active : goal h (Weighted.mass w V) < value w h U l)
    (paid : value w h U l * 2^budget h ≤ ((i+1:ℕ):ℝ)*Weighted.mass w V) :
    value w h (U \ X) l * 2^budget h ≤ (i:ℝ)*Weighted.mass w V := by
  have eq : value w h (U \ X) l + Weighted.mass (damp w 4 l) X = value w h U l := by
    rw [value,fresh_del]; exact sum_sdiff sub
  have enough : Weighted.mass w V ≤ Weighted.mass (damp w 4 l) X * 2^budget h := by
    apply (div_le_iff₀ (by positivity)).mp
    rw [show budget h = (24*h+1)+(5*E h+1052) by unfold budget; omega,pow_add,← div_div]
    exact (div_le_div_of_nonneg_right active.le (by positivity)).trans big
  push_cast at paid
  linarith only [paid,enough,congrArg (fun z : ℝ => z*2^budget h) eq]

lemma finish (ph : 1 ≤ h) (nn : NN w) (pw : 0 < Weighted.mass w V)
    (uv : U ⊆ V) (len : l.length ≤ length h)
    (log : Logged G w (Weighted.mass w V / 2^(2^13*h)) l)
    (stop : value w h U l ≤ goal h (Weighted.mass w V)) :
    Valid G w V (length h) 4 (24*h) (2^13*h) 0 U (∅,clip U l) := by
  have old : Weighted.mass (damp w 4 l) (U \ fresh h U l) ≤ goal h (Weighted.mass w V) := by
    apply le_trans (b:=Weighted.mass w (U \ fresh h U l) / 2^(24*h+1)) _
      (div_le_div_of_nonneg_right (nn.mono (sdiff_subset.trans uv)) (by positivity))
    unfold Weighted.mass
    rw [sum_div]
    apply sum_le_sum
    intro x hx
    obtain ⟨xu,xl⟩ := mem_sdiff.mp hx
    have hi : 8*h ≤ freq l x := le_of_not_gt (fun e => xl (mem_filter.mpr ⟨xu,e⟩))
    exact div_le_div_of_nonneg_left (nn x) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have ok : StabGen.Stage G w V (length h) 4 (24*h) (2^13*h) (U \ ∅) l := by
    rw [sdiff_empty]
    refine ⟨fun f => (slot_len l f).trans len,log,?_⟩
    apply (((damp_nn nn _ _).diff U (fresh h U l)).trans (add_le_add old stop)).trans
    rw [goal,pow_succ,← div_div]
    linarith
  simpa only [sdiff_empty] using Valid.make pw nn uv (empty_subset _) (le_refl 0) ok

end Lemmata.PerfectComm.Paper.Old
