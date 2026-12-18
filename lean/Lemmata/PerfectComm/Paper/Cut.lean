module

public import Lemmata.PerfectComm.Deterministic.Sharp.Alternative

@[expose] public section

/-! The weighted cut of §4 and Appendix B. We use a shorter proof.
After the row split, the original pivot closes the pentagon. This
avoids a second and third split. The same bounded-depth family of sets
is searched here and in the uniform deterministic LP generator. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper.Cut
open Finset Classical Lemmata.PerfectComm.Weighted StabGen StabGen.Sharp
variable {α : Type} [Fintype α] {G F : SimpleGraph α} {w : α → ℝ} {V X Y : Finset α}

/-- In units of a 2⁻²¹ fraction, a sparse set must weigh at least 8192. -/
def lightSet (F : SimpleGraph α) (w : α → ℝ) (X : Finset α) :=
  8192 ≤ Weighted.mass w X ∧ Sparse F w X (Weighted.mass w X / 16) ∧
    (X.card ≤ 1 ∨ ∀ x ∈ X, w x < 1)

def good (G : SimpleGraph α) (w : α → ℝ) (c : Choice α) : Prop :=
  if c.1 then Sharp.Hole (color G c.2.1) w c.2.2.1 c.2.2.2
  else lightSet (color G c.2.1) w c.2.2.1

def menu (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) :=
  let L := pool G w V 32
  (flags ×ˢ flags ×ˢ L ×ˢ L).filter (good G w)

private theorem small_atoms (nn : NN w) (full : Weighted.mass w V = 2097152)
    (pair : ∀ {F X Y}, Way G F → Form G w V 32 X → Form G w V 32 Y → ¬ Sharp.Hole F w X Y)
    (set : ∀ {F X}, Way G F → Form G w V 32 X → ¬ lightSet F w X) (x : α) : w x < 1 := by
  have one := (Form.atom G w V x).mono (by decide : 0 ≤ 32)
  have sm : w x < 8192 := by
    by_contra! big
    apply set (Way.self G) one
    refine ⟨by simpa [Weighted.mass] using big,?_,.inl (by simp)⟩
    intro y hy
    rw [mem_singleton.mp hy]
    simp [deg,nbr,Weighted.mass,filter_singleton]
    linarith
  by_contra! big
  have no {F : SimpleGraph α} (o : Way G F) : deg F w V x < 1 := by
    by_contra! many
    apply pair o.compl one (((Form.start G w V).nbrs o x).mono (by decide))
    refine ⟨by simpa [Weighted.mass],many,?_⟩
    intro y hy z hz
    simpa [mem_singleton.mp hy] using (mem_nbr.mp hz).2
  linarith only [full,sm,split_bound nn G V x,no (Way.self G),no (Way.self G).compl]

theorem menu_nonempty (free : No5 G) (nn : NN w) (full : Weighted.mass w V = 2097152)
    (bound : ∀ X, Weighted.mass w X ≤ 2097152) : (menu G w V).Nonempty := by
  have flag (b : Bool) : b ∈ flags := by cases b <;> simp [flags]
  have put {X Y : Finset α} {p f : Bool} (u : Form G w V 32 X) (v : Form G w V 32 Y)
      (ok : good G w (p,f,X,Y)) : (menu G w V).Nonempty := by
    unfold Form at u v
    exact ⟨_,mem_filter.mpr ⟨mem_product.mpr ⟨flag p,mem_product.mpr ⟨flag f,
      mem_product.mpr ⟨u,v⟩⟩⟩,ok⟩⟩
  by_contra none
  have pair {F X Y} (f : Way G F) (u : Form G w V 32 X) (v : Form G w V 32 Y)
      (ok : Sharp.Hole F w X Y) : False := by
    obtain ⟨b,rfl⟩ := f.orient
    exact none (put (p:=true) (f:=b) u v ok)
  have set {F X} (f : Way G F) (u : Form G w V 32 X) (ok : lightSet F w X) : False := by
    obtain ⟨b,rfl⟩ := f.orient
    exact none (put (p:=false) (f:=b) u u ok)
  have tiny := small_atoms nn full pair set
  have blocked : Blocked paperScale G w V := by
    refine ⟨free,nn,full,bound,pair,?_⟩
    rintro F X f u ⟨big,sp⟩
    change 8192 ≤ Weighted.mass w X at big
    change Sparse F w X 512 at sp
    exact set f u ⟨big,sp.sub nn le_rfl (by linarith),.inr fun x _ => tiny x⟩
  have low (x) : deg G w V x ≤ 64000 ∨ deg Gᶜ w V x ≤ 64000 := by
    have d := blocked.low_degree (by norm_num [paperScale]) x
    norm_num [paperScale] at d
    exact d
  have few {F X} (f : Way G F) (u : Form G w V 32 X) (xv : X ⊆ V)
      (sp : ∀ x ∈ X, deg F w V x ≤ 64000) : Weighted.mass w X < 1048576 := by
    by_contra! h
    exact set f u ⟨by linarith,fun x hx =>
      (nn.dmono F xv x).trans ((sp x hx).trans (by linarith)),.inr fun x _ => tiny x⟩
  let L := lower V (deg G w V) 64000
  let T := Form.start G w V
  have cut : Form G w V 1 L := T.trim T (Way.self G) 64000
  have a := few (Way.self G) (cut.mono (by decide)) (filter_subset ..)
    (fun _ hx => (mem_filter.mp hx).2)
  have b := few (Way.self G).compl ((T.diff cut).mono (by decide)) sdiff_subset
    (fun y hy => (low y).resolve_left fun h => (mem_sdiff.mp hy).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩))
  linarith only [a,b,nn.diff V L,full]

def units (w : α → ℝ) (V : Finset α) (x : α) :=
  if x ∈ V then w x * 2097152 / Weighted.mass w V else 0

def find [StabGen.Labels α] (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) : Choice α :=
  let C := menu G (units w V) V
  if e : C.Nonempty then least C e else (false,false,∅,∅)

omit [Fintype α] in
theorem units_mass (w : α → ℝ) (V X : Finset α) :
    Weighted.mass (units w V) X = Weighted.mass w (X ∩ V) * 2097152 / Weighted.mass w V := by
  simp only [units,Weighted.mass,sum_ite_mem,sum_div,sum_mul]

theorem find_ok [StabGen.Labels α] (free : No5 G) (nn : NN w) (p : 0 < Weighted.mass w V) :
    good G (units w V) (find G w V) := by
  have n : NN (units w V) := by
    intro x
    unfold units
    split
    · exact div_nonneg (mul_nonneg (nn x) (by norm_num)) p.le
    · exact le_rfl
  have full : Weighted.mass (units w V) V = 2097152 := by rw [units_mass,inter_self]; field_simp
  have b (X) : Weighted.mass (units w V) X ≤ 2097152 := by
    rw [units_mass,div_le_iff₀ p,mul_comm (2097152:ℝ)]
    exact mul_le_mul_of_nonneg_right (nn.mono inter_subset_right) (by norm_num)
  have ne := menu_nonempty free n full b
  unfold find
  dsimp only
  rw [dite_eq_left ne]
  exact (mem_filter.mp (least_mem _ ne)).2

/-- All conclusions of Lemma 4.2, relative to the starting weight of V. -/
def Result (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (c : Choice α) :=
  let X := c.2.2.1 ∩ V
  let Y := c.2.2.2 ∩ V
  let F := color G c.2.1
  if c.1 then
    Weighted.mass w V / 2^21 ≤ Weighted.mass w X ∧ Weighted.mass w V / 2^21 ≤ Weighted.mass w Y ∧ Anti F X Y
  else
    Weighted.mass w V / 2^8 ≤ Weighted.mass w X ∧ Sparse F w X (Weighted.mass w X / 16) ∧
      (X.card = 1 ∨ ∀ x ∈ X, w x < Weighted.mass w V / 2^21)

theorem weighted_cut [StabGen.Labels α] (free : No5 G) (nn : NN w) (p : 0 < Weighted.mass w V) :
    Result G w V (find G w V) := by
  have h := find_ok free nn p
  let c := find G w V
  let X := c.2.2.1
  let F := color G c.2.1
  change good G (units w V) c at h
  change Result G w V c
  unfold Result good at *
  dsimp only at *
  split at h
  · next e =>
    rw [ite_eq_left e]
    obtain ⟨a,b,t⟩ := h
    rw [units_mass,le_div_iff₀ p] at a b
    exact ⟨by linarith only [a],by linarith only [b],t.sub inter_subset_left inter_subset_left⟩
  · next e =>
    rw [ite_eq_right e]
    obtain ⟨a,sp,small⟩ := h
    rw [units_mass,le_div_iff₀ p] at a
    have big : Weighted.mass w V / 2^8 ≤ Weighted.mass w (X ∩ V) := by unfold X; linarith only [a]
    refine ⟨big,?_,?_⟩
    · intro x hx
      let S := nbr F (X ∩ V) x
      have sub : S ⊆ V := (nbr_sub ..).trans inter_subset_right
      have n : NN (units w V) := by
        intro z
        unfold units
        split
        · exact div_nonneg (mul_nonneg (nn z) (by norm_num)) p.le
        · exact le_rfl
      have le : Weighted.mass (units w V) S ≤ Weighted.mass (units w V) X / 16 :=
        (n.dmono F inter_subset_left x).trans (sp x (mem_inter.mp hx).1)
      rw [units_mass,inter_eq_left.mpr sub,units_mass,div_right_comm,
        div_le_div_iff_of_pos_right p] at le
      change Weighted.mass w S ≤ Weighted.mass w (X ∩ V) / 16
      linarith only [le]
    · rcases small with small|small
      · exact .inl (le_antisymm ((card_le_card inter_subset_left).trans small)
          (card_pos.mpr (nonempty_mass (lt_of_lt_of_le (by positivity) big))))
      · right
        intro x hx
        have h := small x (mem_inter.mp hx).1
        rw [units,ite_eq_left (mem_inter.mp hx).2,div_lt_iff₀ p] at h
        linarith only [h]

end Lemmata.PerfectComm.Paper.Cut
