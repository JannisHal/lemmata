module

public import Lemmata.PerfectComm.Deterministic.Generate

@[expose] public section

/-! A sparse, literal linear system. Each row has a flag (equality or
inequality), a set of columns on its left, and a set on its right.
A column consists of a tree address and either a vertex or the scale
coordinate. The one inhomogeneous equation sets the root scale to one.
No family indexed by the private inputs occurs in this format. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.LP
open Finset Classical

abbrev Col (α : Type) := List ℕ × Option α
abbrev Row (α : Type) := Bool × Finset (Col α) × Finset (Col α)
abbrev System (α : Type) := Finset (Row α)
abbrev Values (α : Type) := Col α → ℝ

variable {α : Type} {k : ℕ} {S T : System α} {z : Values α}

def root (j : Option α) : Col α := ([],j)
def child (i : ℕ) (x : Col α) : Col α := (i::x.1,x.2)

def Holds (z : Values α) (r : Row α) : Prop :=
  if r.1 then (∑ x ∈ r.2.1, z x) = ∑ x ∈ r.2.2, z x
  else (∑ x ∈ r.2.1, z x) ≤ ∑ x ∈ r.2.2, z x

def Solves (S : System α) (z : Values α) := ∀ r ∈ S, Holds z r

def inequalities (S : System α) := S.filter fun r => r.1 = false
def equations (S : System α) := S.filter fun r => r.1 = true

def rename (i : ℕ) (r : Row α) : Row α :=
  (r.1,r.2.1.image (child i),r.2.2.image (child i))

def terminal (U : Finset α) : System α :=
  insert (false,U.image (fun v => root (some v)),{root none})
    (U.image fun v => (false,∅,{root (some v)}))

def keep (D : Fin k → Finset α) (j : Option α) (i : Fin k) : Prop :=
  match j with
  | none => True
  | some v => v ∉ D i

def children (D : Fin k → Finset α) (j : Option α) : Finset (Col α) :=
  (univ.filter (keep D j)).image fun i => child i.val (root j)

variable [Fintype α]

def link (b : Bool) (D : Fin k → Finset α) : System α :=
  if b then
    (univ : Finset (Fin k × Option α)).image fun t =>
      (true,{root t.2},{child t.1.val (root t.2)})
  else
    (univ : Finset (Option α)).image fun j => (true,{root j},children D j)

def compile : Tree α Unit → System α
  | .done U _ => terminal U
  | .ask b k D T => link b D ∪ univ.biUnion (fun i : Fin k => (compile (T i)).image (rename i.val))

omit [Fintype α] in
theorem child_inj (i : ℕ) : Function.Injective (child (α:=α) i) := by
  rintro ⟨p,x⟩ ⟨r,y⟩ h
  simpa [child] using h

omit [Fintype α] in
theorem holds_rename (z : Values α) (i : ℕ) (r : Row α) :
    Holds z (rename i r) ↔ Holds (z ∘ child i) r := by
  simp only [Holds,rename,sum_image (child_inj i).injOn,Function.comp_apply]

omit [Fintype α] in
theorem terminal_iff {U : Finset α} :
    Solves (terminal U) z ↔
      (∑ v ∈ U, z (root (some v))) ≤ z (root none) ∧ ∀ v ∈ U, 0 ≤ z (root (some v)) := by
  have inj : Function.Injective (fun v : α => root (some v)) := by
    intro x y h
    simpa [root] using h
  simp only [Solves,terminal,forall_mem_insert,forall_mem_image,Holds,Bool.false_eq_true,
    ↓reduceIte,sum_image inj.injOn,sum_singleton,sum_empty]

omit [Fintype α] in
theorem sum_children (z : Values α) (D : Fin k → Finset α) (j : Option α) :
    ∑ x ∈ children D j, z x =
      ∑ i : Fin k, if keep D j i then z (child i.val (root j)) else 0 := by
  have inj : Function.Injective (fun i : Fin k => child i.val (root j)) := by
    intro x y h
    apply Fin.ext
    simpa [child,root] using h
  rw [children,sum_image inj.injOn,sum_filter]

theorem copy_iff {D : Fin k → Finset α} :
    Solves (link true D) z ↔
      ∀ (i : Fin k) (j : Option α), z (root j) = z (child i.val (root j)) := by
  simp only [Solves,link,↓reduceIte,forall_mem_image,mem_univ,true_implies,Holds,sum_singleton]
  exact ⟨fun h i j => @h (i,j),fun h t => h t.1 t.2⟩

theorem sum_iff {D : Fin k → Finset α} :
    Solves (link false D) z ↔
     (z (root none) = ∑ i : Fin k, z (child i.val (root none))) ∧
     ∀ v : α, z (root (some v)) =
       ∑ i : Fin k, if v ∉ D i then z (child i.val (root (some v))) else 0 := by
  simp only [Solves,link,Bool.false_eq_true,↓reduceIte,forall_mem_image,mem_univ,true_implies,
    Holds,sum_singleton,sum_children]
  have agree (v : α) : (∑ i : Fin k, if keep D (some v) i then z (child i.val (root (some v))) else 0) =
      ∑ i : Fin k, if v ∉ D i then z (child i.val (root (some v))) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : v ∈ D i <;> simp [keep,h]
  constructor
  · intro h
    exact ⟨by simpa [keep] using @h none,fun v => (@h (some v)).trans (agree v)⟩
  · rintro ⟨e,h⟩ (_ | v)
    · simpa [keep] using e
    · exact (h v).trans (agree v).symm

theorem asks {b : Bool} {D : Fin k → Finset α} {T : Fin k → Tree α Unit} :
    Solves (compile (.ask b k D T)) z ↔
      Solves (link b D) z ∧ ∀ i, Solves (compile (T i)) (z ∘ child i.val) := by
  simp only [compile,Solves,forall_mem_union]
  apply and_congr_right
  intro _
  constructor
  · intro h i r hr
    exact (holds_rename ..).mp (h _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hr⟩))
  · intro h r hr
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (holds_rename ..).mpr (h i s hs)

def glue (r : Option α → ℝ) (Z : Fin k → Values α) : Values α
  | ([],j) => r j
  | (i::p,j) => if hi : i < k then Z ⟨i,hi⟩ (p,j) else 0

omit [Fintype α] in
@[simp] theorem glue_root (r : Option α → ℝ) (Z : Fin k → Values α) (j : Option α) :
    glue r Z (root j) = r j := rfl

omit [Fintype α] in
@[simp] theorem glue_child (r : Option α → ℝ) (Z : Fin k → Values α) (i : Fin k) (x : Col α) :
    glue r Z (child i.val x) = Z i x := by simp [glue,child,i.isLt]

omit [Fintype α] in
@[simp] theorem glue_sub (r : Option α → ℝ) (Z : Fin k → Values α) (i : Fin k) :
    glue r Z ∘ child i.val = Z i := by ext x; exact glue_child r Z i x

end Lemmata.PerfectComm.StabGen.LP
