module

public import Lemmata.PerfectComm.Deterministic.Tree

@[expose] public section

/-! A working tree is represented by two finite tables keyed by addresses.
A branch stores its owner and the ordered list of exclusions. A leaf
stores its surviving set and the current public state. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Tree
open Finset Classical
variable {A B C D : Type} {k : ℕ} {b : Bool} {E : Fin k → Finset A}
  {T : Tree A B} {U : Finset A} {v : B} {p : List ℕ}

abbrev Table (X : Type) := Finset (List ℕ × X)
abbrev Header (A : Type) := Bool × List (Finset A)
abbrev Leaf (A B : Type) := Finset A × B
abbrev Data (A B : Type) := Table (Header A) × Table (Leaf A B)

def shift (p : List ℕ) (e : List ℕ × B) : List ℕ × B := (p ++ e.1,e.2)

def branch (L : Fin k → Table B) : Table B :=
  univ.biUnion fun i => (L i).image (shift [i.val])

theorem mem_branch {L : Fin k → Table B} {x : List ℕ × B} :
    x ∈ branch L ↔ ∃ i y, y ∈ L i ∧ shift [i.val] y = x := by
  simp [branch]

def heads : Tree A B → Table (Header A)
  | .done _ _ => ∅
  | .ask b _ E T => insert ([],b,List.ofFn E) (branch fun i => heads (T i))

def tips : Tree A B → Table (Leaf A B)
  | .done U v => {([],U,v)}
  | .ask _ _ _ T => branch fun i => tips (T i)

def records (T : Tree A B) : Data A B := (T.heads,T.tips)

def plug (L : Table (Leaf A B)) (F : Finset A → B → Table C) : Table C :=
  L.biUnion (fun e => (F e.2.1 e.2.2).image (shift e.1))

@[simp] theorem shift_nil (x : List ℕ × B) : shift [] x = x := rfl

theorem shift_comp (i : ℕ) (p : List ℕ) :
    (shift [i] : List ℕ × B → _) ∘ shift p = shift (i::p) := rfl

theorem branch_union [DecidableEq B] (L M : Fin k → Table B) :
    branch (fun i => L i ∪ M i) = branch L ∪ branch M := by
  simp only [branch,image_union,biUnion_union]
  ext; simp

theorem plug_done (U : Finset A) (v : B) (F : Finset A → B → Table C) :
    plug {([],U,v)} F = F U v := by
  rw [plug,singleton_biUnion]
  exact image_id

theorem plug_branch (L : Fin k → Table (Leaf A B)) (F : Finset A → B → Table C) :
    plug (branch L) F = branch fun i => plug (L i) F := by
  simp only [plug,branch,biUnion_biUnion,image_biUnion,biUnion_image,image_image]
  rfl

theorem heads_bind (T : Tree A B) (F : Finset A → B → Tree A C) :
    (T.bind F).heads = T.heads ∪ plug T.tips (fun S v => (F S v).heads) := by
  induction T with
  | done => rw [bind,heads,tips,empty_union,plug_done]
  | ask b k E T ih =>
    rw [bind,heads,heads,tips,plug_branch]
    simp only [ih,branch_union,insert_union]

theorem tips_bind (T : Tree A B) (F : Finset A → B → Tree A C) :
    (T.bind F).tips = plug T.tips (fun S v => (F S v).tips) := by
  induction T with
  | done => rw [bind,tips,plug_done]
  | ask b k E T ih =>
    rw [bind,tips,tips,plug_branch]
    simp only [ih]

theorem tip_bind {F : Finset A → B → Tree A C} {x : List ℕ × Leaf A C}
    (m : x ∈ (T.bind F).tips) :
    ∃ e ∈ T.tips, ∃ y ∈ (F e.2.1 e.2.2).tips, shift e.1 y = x := by
  simpa only [tips_bind,plug,mem_biUnion,mem_image] using m

theorem tip_send [Labels B] {V : Finset A} {L : Finset B} {d : B → Finset A}
    {x : List ℕ × Leaf A B} (m : x ∈ (send V b L d).tips) : x.2.2 ∈ L := by
  rw [send,tips] at m
  obtain ⟨i,y,h,rfl⟩ := mem_branch.mp m
  rw [tips,mem_singleton] at h
  rw [h]
  exact nth_mem _ _

theorem bind_assoc (T : Tree A B) (F : Finset A → B → Tree A C)
    (H : Finset A → C → Tree A D) :
    (T.bind F).bind H = T.bind (fun S v => (F S v).bind H) := by
  induction T with
  | done => rfl
  | ask b k E T ih => simp only [bind,ih]

theorem bind_done (T : Tree A B) : T.bind done = T := by
  induction T with
  | done => rfl
  | ask b k E T ih => simp only [bind,ih]

theorem bind_congr {F H : Finset A → B → Tree A C}
    (eq : ∀ e ∈ T.tips, F e.2.1 e.2.2 = H e.2.1 e.2.2) : T.bind F = T.bind H := by
  induction T with
  | done U v => exact eq _ (mem_singleton_self _)
  | ask b k E T ih =>
    rw [bind,bind]
    congr 1
    funext i
    apply ih
    intro x hx
    exact eq (shift [i.val] x) (mem_branch.mpr ⟨i,x,hx,rfl⟩)

theorem nodes_pos (T : Tree A B) : 1 ≤ T.nodes := by
  cases T <;> simp [nodes]

theorem nodes_le_bind (T : Tree A B) (F : Finset A → B → Tree A C) :
    T.nodes ≤ (T.bind F).nodes := by
  induction T with
  | done => exact nodes_pos _
  | ask b k E T ih =>
    rw [bind,nodes,nodes]
    exact Nat.add_le_add_left (sum_le_sum (fun i _ => ih i)) _

theorem child_lt (b : Bool) (E : Fin k → Finset A) (T : Fin k → Tree A B) (i : Fin k) :
    (T i).nodes < (ask b k E T).nodes := by
  rw [nodes,add_comm]
  exact Nat.lt_succ_of_le (single_le_sum (f:=fun i => (T i).nodes)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem arity_lt (b : Bool) (E : Fin k → Finset A) (T : Fin k → Tree A B) :
    k < (ask b k E T).nodes := by
  rw [nodes,add_comm]
  apply Nat.lt_succ_of_le
  simpa using sum_le_sum (s:=univ) (fun (i : Fin k) _ => nodes_pos (T i))

theorem nodes_part (T : Tree A B) (F : Finset A → B → Tree A C)
    {e : List ℕ × Leaf A B} (m : e ∈ T.tips) :
    (F e.2.1 e.2.2).nodes ≤ (T.bind F).nodes := by
  induction T generalizing e with
  | done U v => rw [tips,mem_singleton] at m; rw [m]; exact le_rfl
  | ask b k E T ih =>
    rw [tips] at m
    obtain ⟨i,y,h,rfl⟩ := mem_branch.mp m
    exact (ih i h).trans (child_lt b E (fun j => (T j).bind F) i).le

theorem nodes_map (T : Tree A B) (F : Finset A → B → C) :
    (T.bind fun S v => done S (F S v)).nodes = T.nodes := by
  induction T with
  | done => rfl
  | ask b k E T ih => simp only [bind,nodes,ih]

end Lemmata.PerfectComm.StabGen.Tree
