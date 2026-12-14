module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Calm

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A center path with indexed arms. On each arm the lowest interior
position is 0 and the top one is t. Edges are indexed by children. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ}

abbrev Pos (k t : ℕ) := Fin k ⊕ (Fin k × Fin (t+1))
abbrev Role (k t : ℕ) := Pos k t ⊕ Fin k
abbrev c (t : ℕ) : Fin k → Pos k t := Sum.inl
abbrev x (i : Fin k) (j : Fin (t+1)) : Pos k t := Sum.inr (i,j)
abbrev mid : Pos k t → Role k t := Sum.inl
abbrev ep (t : ℕ) : Fin k → Role k t := Sum.inr
abbrev tip (t : ℕ) (i : Fin k) : Pos k t := x i 0
abbrev topX (t : ℕ) (i : Fin k) : Pos k t := x i (Fin.last t)

def pair (i : Fin k) (j : Fin t) : Finset (Role k t) := {mid (x i j.castSucc),mid (x i j.succ)}
def arm (t : ℕ) (i : Fin k) : Finset (Role k t) :=
  insert (ep t i) (univ.image fun j => mid (x i j))
def rest (i : Fin k) (j : Fin t) : Finset (Role k t) :=
  univ \ insert (ep t i) ((univ.filter (· ≤ j.succ)).image fun z => mid (x i z))

@[simp] lemma card_interior (k t : ℕ) : Fintype.card (Pos k t) = (t+2)*k := by
  simp [Pos]; ring
@[simp] lemma card_role (k t : ℕ) : Fintype.card (Role k t) = (t+3)*k := by
  simp [Role]; ring

lemma js_ne (j : Fin t) : j.castSucc ≠ j.succ := fun h => by
  have := congrArg Fin.val h
  simp at this

@[simp] lemma card_pair (i : Fin k) (j : Fin t) : (pair i j).card = 2 := by
  simp [pair,mid,x,js_ne]

@[simp] lemma card_arm (t : ℕ) (i : Fin k) : (arm t i).card = t+2 := by
  rw [arm,card_insert_of_notMem (by simp [ep,mid]),
    card_image_of_injective _ (by intro h l he; simpa [mid,x] using he)]
  simp

@[simp] lemma rest_pair (i : Fin k) (j : Fin t) : Disjoint (rest i j) (pair i j) := by
  simp [disjoint_right,rest,pair,ep,mid,x,Fin.le_def]

@[simp] lemma in_arm (i : Fin k) (j : Fin (t+1)) : mid (x i j) ∈ arm t i := by
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))

lemma separate {i l : Fin k} (h : i ≠ l) : Disjoint (arm t i) (arm t l) := by
  simp [disjoint_left,arm,ep,mid,x,h,h.symm]

def parent : Pos k t → Pos k t
  | .inl i => c t (back i)
  | .inr (i,h) => if hl : h.val < t then x i ⟨h.val+1,by omega⟩ else c t i

def level : Pos k t → ℕ
  | .inl i => i.val
  | .inr (i,h) => i.val + (t-h.val) + 1

@[simp] lemma parent_topX (t : ℕ) (i : Fin k) : parent (topX t i) = c t i := by
  simp [parent]

@[simp] lemma parent_x (i : Fin k) (j : Fin t) :
    parent (x i j.castSucc) = x i j.succ := by
  simp [parent,x,j.isLt,Fin.succ]

def Tip (p : Pos k t) := ∃ i, p = tip t i
@[simp] lemma at_tip (t : ℕ) (i : Fin k) : Tip (tip t i) := ⟨i,rfl⟩
@[simp] lemma no_tip_c (t : ℕ) (i : Fin k) : ¬ Tip (c t i) := by simp [Tip,c,tip,x]
@[simp] lemma tip_iff (i : Fin k) (h : Fin (t+1)) : Tip (x i h) ↔ h = 0 := by
  simp [Tip,x,tip]

variable [NeZero k]

abbrev center (k t : ℕ) [NeZero k] : Pos k t := c t 0
def edges (k t : ℕ) [NeZero k] := univ.erase (center k t)
def ends (p : Pos k t) : Finset (Pos k t) := {p,parent p}
def inc (p : Pos k t) := (edges k t).filter (fun q => p ∈ ends q)

@[simp] lemma in_edges (p : Pos k t) : p ∈ edges k t ↔ p ≠ center k t := by simp [edges]
@[simp] lemma edges_card (k t : ℕ) [NeZero k] :
    (edges k t).card = (t+2)*k-1 := by
  rw [edges,card_erase_of_mem (mem_univ _),card_univ,card_interior]

@[simp] lemma x_edge (i : Fin k) (j : Fin (t+1)) : x i j ∈ edges k t := by
  simp [x,center,c]

lemma lower {p : Pos k t} (h : p ∈ edges k t) : level (parent p) < level p := by
  rcases p with i | ⟨i,j⟩
  · have hi : i ≠ 0 := by simpa [center,c] using h
    have ht : i.val ≠ 0 := fun he => hi (Fin.ext he)
    simp only [parent,c,level,back]
    omega
  · simp only [parent]
    split <;> simp only [level] <;> omega

lemma distinct {p : Pos k t} (h : p ∈ edges k t) : p ≠ parent p :=
  fun he => ne_of_lt (lower h) (congrArg level he.symm)

lemma ends_card {p : Pos k t} (h : p ∈ edges k t) : (ends p).card = 2 := by
  simp [ends,distinct h]

lemma ends_inj {p q : Pos k t} (hp : p ∈ edges k t) (hq : q ∈ edges k t)
    (he : ends p ⊆ ends q) : p = q := by
  have hs := he (show p ∈ ends p by simp [ends])
  have ht := he (show parent p ∈ ends p by simp [ends])
  simp only [ends,mem_insert,mem_singleton] at hs ht
  rcases hs with h | h
  · exact h
  · have hh := ht.resolve_right (fun hh => distinct hp (h.trans hh.symm))
    have hz := lower hp
    rw [hh, h] at hz
    exact (not_lt.mpr (lower hq).le hz).elim

lemma inc_nonempty (p : Pos k t) : (inc p).Nonempty := by
  by_cases he : p = center k t
  · subst p
    exact ⟨topX t 0,mem_filter.mpr ⟨x_edge _ _,mem_insert_of_mem (by simp [center])⟩⟩
  · exact ⟨p,by simp [inc,ends,he]⟩

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
