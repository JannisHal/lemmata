module

public import Lemmata.PerfectComm.Paper.Time.Protect

@[expose] public section

/-! Finite control for a stage. Each frame stores the input domain, starting weights, inherited reserve, and first report. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated hiding width
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

namespace Call
open Paper (width sparsity)
open Paper.Schedule (progress)
variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {F : SimpleGraph A}
  {i j k J u d : ℕ} {V : Finset A} {w : A → ℝ}

abbrev Answer (A : Type) := Paper.Report A
abbrev Context (A : Type) := (A → ℝ) × Finset A
abbrev Frame (A : Type) := Finset A × Context A × Answer A
abbrev State (A : Type) := Context A × Answer A × List (Frame A)

def empty (A : Type) : Answer A := (∅,[])
def init (A : Type) : State A := ((Finish.white,∅),empty A,[])
def top (z : State A) : Frame A := z.2.2.headD (∅,z.1,empty A)
def back (c : Context A) (s : List (Frame A)) (V : Finset A) (r : Answer A) :
    Tree A (State A) := .done V (c,r,s)
def enter (V : Finset A) (z : State A) : State A :=
  (z.1,empty A,(V,z.1,empty A)::z.2.2)
def change (a t : ℕ) (V : Finset A) (w : A → ℝ) (l : Logbook A) :=
  if 0 < Weighted.mass w V then Paper.weight w a (t+2) l else w
def middle (u i : ℕ) (z : State A) : State A :=
  let p := top z
  let c := p.2.1
  let r := z.2.1
  ((change (2^i) (progress u i) p.1 c.1 r.2,r.1 ∪ c.2),empty A,(p.1,c,r)::z.2.2.tail)

def amend (F : SimpleGraph A) (J u i : ℕ) (V : Finset A) (w : A → ℝ) (Z : Finset A)
    (ρ : Answer A) : Tree A (Answer A) :=
  if 0 < Weighted.mass w V then
    let X := Z \ ρ.1
    let M := Merge.mixed X ρ.2
    let Y := X \ M
    let R := ρ.1 ∪ Merge.points X ρ.2
    protect (M ∪ ρ.1) (Det.run (params u J i) F Y (StabGen.unit w V) (clip Y ρ.2)) fun U s =>
      let Z' := U ∪ (M ∪ ρ.1)
      .done Z' (R,clip (Z' \ R) s)
  else .done V (empty A)

def combine (F : SimpleGraph A) (J u i : ℕ) (p : Frame A) (X : Finset A) (σ : Answer A) :=
  let ρ := p.2.2
  amend F J u i p.1 p.2.1.1 (X ∪ ρ.1) (ρ.1 ∪ σ.1,σ.2 ++ ρ.2)

def dispatch (F : SimpleGraph A) (J u : ℕ) (cmd : Command) (V : Finset A) (z : State A) :
    Tree A (State A) :=
  if cmd.1 = 0 then
    (shield z.1.2 (Paper.Base.build F u V z.1.1)).bind (back z.1 z.2.2)
  else if cmd.1 = 1 then .done V (enter V z)
  else if cmd.1 = 2 then .done (V \ z.2.1.1) (middle u cmd.2 z)
  else
    let p := top z
    (shield p.2.1.2 (combine F J u cmd.2 p V z.2.1)).bind (back p.2.1 z.2.2.tail)

def walk (F : SimpleGraph A) (J u : ℕ) :
    List Command → Finset A → State A → Tree A (State A)
  | [],V,z => .done V z
  | c::cs,V,z => (dispatch F J u c V z).bind (walk F J u cs)

theorem walk_append (L M : List Command) (V : Finset A) (z : State A) :
    walk F J u (L ++ M) V z = (walk F J u L V z).bind (walk F J u M) := by
  induction L generalizing V z with
  | nil => rfl
  | cons c L ih =>
    simp only [List.cons_append,walk,Tree.bind_assoc]
    exact congrArg _ (funext fun U => funext (ih U))

theorem walk_single (c : Command) (V : Finset A) (z : State A) :
    walk F J u [c] V z = dispatch F J u c V z := by
  rw [walk]
  exact Tree.bind_done _

theorem walk_succ {L : List Command} (h : i < L.length) (V : Finset A) (z : State A) :
    walk F J u (L.take (i+1)) V z =
      (walk F J u (L.take i) V z).bind (dispatch F J u L[i]) := by
  rw [List.take_succ_eq_append_getElem h,walk_append]
  congr 1
  funext U w
  exact walk_single ..

theorem walk_mono (F : SimpleGraph A) (J u : ℕ) (L : List Command) (V : Finset A) (z : State A) :
    Monotone fun k => (walk F J u (L.take k) V z).nodes := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < L.length
  · rw [walk_succ h]
    exact Tree.nodes_le_bind ..
  · rw [List.take_of_length_le (not_lt.mp h),List.take_of_length_le (by omega)]

lemma command_lt {x : Command} (hx : x ∈ script i) (ne : x.1 ≠ 0) : x.2 < i := by
  induction i with
  | zero => rw [script,List.mem_singleton] at hx; exact (ne (congrArg Prod.fst hx)).elim
  | succ i ih =>
    simp only [script,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | m | rfl | m | rfl
    · simp
    · exact Nat.lt_succ_of_le (command_le m).2
    · simp
    · exact Nat.lt_succ_of_le (command_le m).2
    · simp
end Call

end Lemmata.PerfectComm.StabGen.Time
