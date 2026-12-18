module

public import Lemmata.PerfectComm.Paper.Mixed
public import Lemmata.PerfectComm.Deterministic.Marked

@[expose] public section

/-! Give the two orientations disjoint palettes inside one interval
of 2m indices. A draw needs colors from at most one palette. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm.Multi (slots demand)
open Lemmata.PerfectComm (Perfect)
variable {α : Type} {G : SimpleGraph α} {l : Logbook α} {m i j : ℕ}
  {S Y : Finset α} {f : Bool} {x : α}

def who (m j : ℕ) := decide (j < m)
def index (m : ℕ) (f : Bool) (j : ℕ) := if f then j else m+j
def rank (m j : ℕ) := if j < m then j else j-m
def colors (m : ℕ) (f : Bool) (i : ℕ) := (range i).filter fun j => who m j = f

def owner (l : Logbook α) (x : α) := decide (0 < hits true x l)
def zone (l : Logbook α) (Y : Finset α) (f : Bool) :=
  Y.filter fun x => 0 < hits f x l
def need (l : Logbook α) (x : α) := demand (owner l x) l x
def palette (l : Logbook α) (m : ℕ) (x : α) := colors m (owner l x) (2*m)

lemma need_eq (unmixed : Merge.Unmixed Y l) (xy : x ∈ Y) : need l x = freq l x / 2 := by
  unfold need owner demand freq
  rcases unmixed x xy with a | b
  · simp [a]
  · by_cases h : 0 < hits true x l
    · simp [h,b]
    · simp [Nat.eq_zero_of_not_pos h,b]

lemma zone_mem (xy : x ∈ Y) (pos : 0 < need l x) (eq : who m i = owner l x) :
    x ∈ zone l Y (who m i) := by
  rw [eq]
  unfold need demand at pos
  exact mem_filter.mpr ⟨xy,by omega⟩

lemma index_inj (m : ℕ) (f : Bool) : Function.Injective (index m f) := by
  intro i j
  cases f <;> simp [index]

lemma at_index (hj : j < m) (f : Bool) : who m (index m f j) = f ∧
    rank m (index m f j) = j ∧ index m f j < 2*m := by
  cases f <;> simp [index,rank,who,hj] <;> omega

lemma colors_eq (m : ℕ) (f : Bool) : colors m f (2*m) = (range m).image (index m f) := by
  ext j
  simp only [colors,mem_filter,mem_range,mem_image]
  constructor
  · rintro ⟨hj,rfl⟩
    refine ⟨rank m j,?_,?_⟩ <;> by_cases e : j < m <;> simp [rank,index,who,e] <;> omega
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(at_index hk f).2.2,(at_index hk f).1⟩

lemma colors_size (m : ℕ) (f : Bool) : (colors m f (2*m)).card = m := by
  rw [colors_eq,card_image_of_injective _ (index_inj ..),card_range]

lemma colors_step (m : ℕ) (f : Bool) (i : ℕ) :
    colors m f (i+1) = if who m i = f then insert i (colors m f i) else colors m f i := by
  simp only [colors,range_add_one,filter_insert]

lemma colors_count (m : ℕ) (f : Bool) (i : ℕ) :
    (colors m f (i+1)).card = (if who m i = f then 1 else 0) + (colors m f i).card := by
  have no : i ∉ colors m f i := by simp [colors]
  rw [colors_step]; split <;> simp [no,add_comm]

lemma need_le (len : ∀ f, slots f l ≤ 2*m) (x : α) : need l x ≤ m :=
  Marked.size (len _) x

variable [Fintype α] [StabGen.Labels α]

def assign (G : SimpleGraph α) (l : Logbook α) (m : ℕ) (S : Finset α) (x : α) :=
  let f := owner l x
  (Paint.assigned (color G f) m (Marked.requests l f S) x).image (index m f)

lemma assigned_subset (G : SimpleGraph α) (l : Logbook α) (m : ℕ) (S : Finset α) (x : α) :
    assign G l m S x ⊆ palette l m x := by
  rw [palette,colors_eq]
  exact image_mono _ (filter_subset ..)

lemma assigned_size (pg : Perfect G) (clear : Clear G l S)
    (len : ∀ f, slots f l ≤ 2*m) (x : α) (hx : x ∈ S) :
    (assign G l m S x).card = need l x := by
  unfold assign
  dsimp only
  rw [card_image_of_injective _ (index_inj ..),
    Paint.assigned_card (perfect_color pg _) (Marked.load (len _) clear)]
  exact ite_eq_left hx

lemma assigned_at (h : i ∈ assign G l m S x) :
    rank m i ∈ Paint.assigned (color G (who m i)) m (Marked.requests l (who m i) S) x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have jlt : j < m := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨h₁,h₂,_⟩ := at_index jlt (owner l x)
  rw [h₁,h₂]
  exact hj

lemma assigned_stable (pg : Perfect G) (clear : Clear G l S)
    (len : ∀ f, slots f l ≤ 2*m) (hi : i < 2*m) :
    (color G (who m i))ᶜ.IsClique (Sweep.members (assign G l m S) i : Set α) := by
  have r : rank m i < m := by unfold rank; split <;> omega
  have st := Paint.assigned_stable (perfect_color pg (who m i)) (Marked.load (len _) clear) r
  intro x hx y hy ne
  exact st (mem_filter.mpr ⟨mem_univ _,assigned_at (mem_filter.mp hx).2⟩)
    (mem_filter.mpr ⟨mem_univ _,assigned_at (mem_filter.mp hy).2⟩) ne

end Lemmata.PerfectComm.Paper.Det
