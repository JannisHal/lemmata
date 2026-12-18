module

public import Lemmata.PerfectComm.Paper.Time.Tables

@[expose] public section

/-! Protecting a reserve is a single pass over node headers, preserving all leaf records. -/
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

open StabGen.Tree
section
variable {A B C : Type} (P R : Finset A) (T : Tree A B) (F : Finset A → B → Tree A C)

/-- Remove the reserved vertices from all deletion sets. -/
def shield (P : Finset A) : Tree A B → Tree A B
  | .done U x => .done U x
  | .ask b k D T => .ask b k (fun i => D i \ P) (fun i => shield P (T i))

theorem protect_eq : protect P T F = (shield P T).bind F := by
  induction T with
  | done => rfl
  | ask _ _ _ _ ih => simp only [protect,shield,Tree.bind,ih]

theorem shield_bind : shield P (T.bind F) = (shield P T).bind (fun U x => shield P (F U x)) := by
  induction T with
  | done => rfl
  | ask _ _ _ _ ih => simp only [shield,Tree.bind,ih]

theorem shield_union : shield P (shield R T) = shield (R ∪ P) T := by
  induction T with
  | done => rfl
  | ask _ _ _ _ ih =>
    have eq (X : Finset A) : (X \ R) \ P = X \ (R ∪ P) := by ext; simp; tauto
    simp only [shield,ih,eq]

theorem shield_empty : shield ∅ T = T := by
  induction T with
  | done => rfl
  | ask _ _ _ _ ih => simp only [shield,sdiff_empty,ih]

theorem shield_nodes : (shield P T).nodes = T.nodes := by
  induction T with
  | done => rfl
  | ask _ _ _ _ ih => simp only [shield,nodes,ih]

theorem shield_tips : (shield P T).tips = T.tips := by
  induction T with
  | done => rfl
  | ask _ _ _ _ ih => simp only [shield,tips,ih]

def exclude (P : Finset A) (e : List ℕ × Header A) :=
  (e.1,e.2.1,e.2.2.map fun D => D \ P)

theorem shield_heads : (shield P T).heads = T.heads.image (exclude P) := by
  induction T with
  | done => simp [shield,heads]
  | ask b k D T ih =>
    have eq (i : ℕ) : (shift [i] : List ℕ × Header A → _) ∘ exclude P =
        exclude P ∘ shift [i] := rfl
    simp only [shield,heads,ih,image_insert,branch,biUnion_image,image_image,eq]
    congr 1
    · simp [exclude,List.map_ofFn,Function.comp_def]
    · ext; simp
end

variable {β : I → Type} [∀ i, Codec (β i)] {T : ∀ i, Tree (α i) (β i)}

omit [∀ i, Fintype (α i)] in
theorem Prepared.shielded (p : Known s V) (w : Prepared s T) :
    Prepared s (fun i => shield (V i) (T i)) := by
  unfold Prepared records
  simp only [shield_heads,shield_tips]
  refine Known.pair ?_ w.known.snd
  apply w.known.fst.image
  intro J t u d x n _
  apply n.fst.pair
  apply n.snd.fst.pair
  apply n.snd.snd.map
  intro K t' v e z r _
  exact r.diff (p.pull (e.trans d))

omit [∀ i, Codec (α i)] [∀ i, Fintype (α i)] [∀ i, Codec (β i)] in
theorem Few.unshield (p : Few s (fun i => shield (V i) (T i))) : Few s T :=
  p.mono (fun _ => (shield_nodes ..).symm.le)

end Lemmata.PerfectComm.StabGen.Time
