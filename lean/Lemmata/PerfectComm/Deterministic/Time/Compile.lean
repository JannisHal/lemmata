module

public import Lemmata.PerfectComm.Deterministic.Time.Prepared
public import Lemmata.PerfectComm.Deterministic.Rows

@[expose] public section

/-! Recovering the actual sparse rows from the two generated tables.
All address renamings are list concatenations. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical StabGen.Tree LP
variable {A B : Type} [Fintype A] {k : ℕ}

def rebase (p : List ℕ) (r : Row A) : Row A :=
  (r.1,r.2.1.image (shift p),r.2.2.image (shift p))

omit [Fintype A] in
@[simp] theorem rebase_nil (r : Row A) : rebase [] r = r := by
  simp [rebase,show (shift [] : Col A → Col A) = id from rfl]

omit [Fintype A] in
theorem rebase_cons (i : ℕ) (p : List ℕ) (r : Row A) :
    rebase (i::p) r = rename i (rebase p r) := by
  simp only [rebase,rename,image_image]
  rfl

def emit (F : B → System A) (L : Table B) :=
  L.biUnion fun t => (F t.2).image (rebase t.1)

omit [Fintype A] in
theorem emit_branch (F : B → System A) (L : Fin k → Table B) :
    emit F (branch L) =
      univ.biUnion (fun i => (emit F (L i)).image (rename i.val)) := by
  simp only [emit,branch,biUnion_biUnion,image_biUnion,biUnion_image,image_image,
    Function.comp_def,shift,List.cons_append,List.nil_append]
  congr 1
  funext i
  congr 1
  funext e
  apply image_congr
  exact fun _ _ => rebase_cons ..

def restore (v : Header A) := link v.1 v.2.get

theorem restore_eq (b : Bool) (D : Fin k → Finset A) :
    restore (b,List.ofFn D) = link b D := by
  generalize e : List.ofFn D = L
  have eq : k = L.length := by rw [← e,List.length_ofFn]
  subst k
  have d : D = L.get := List.ofFn_injective (e.trans (List.ofFn_get _).symm)
  rw [d]
  rfl

omit [Fintype A] in
theorem rebase_id : (rebase [] : Row A → Row A) = id := funext rebase_nil

theorem emitted (T : Tree A Unit) :
    emit restore T.heads ∪ emit (fun t => terminal t.1) T.tips = compile T := by
  induction T with
  | done U v => simp [emit,heads,tips,compile,rebase_id]
  | ask b k E T ih =>
    rw [heads,tips,compile,emit_branch]
    have root (L : Table (Header A)) :
        emit restore (insert ([],b,List.ofFn E) L) = link b E ∪ emit restore L := by
      simp only [emit,biUnion_insert,restore_eq]
      simp [rebase_id]
    rw [root,emit_branch,union_assoc,← biUnion_union]
    congr 1
    apply biUnion_congr rfl
    intro i _
    rw [← image_union,ih]

end Lemmata.PerfectComm.StabGen.Time
end


noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open StabGen.Tree

variable {γ : I → Type} [∀ i, Codec (γ i)]
  {T : ∀ i, Tree (α i) (β i)} {F : ∀ i, Finset (α i) → β i → Tree (α i) (γ i)}
  {V : ∀ i, Finset (α i)} {e : I → Bool}

open LP

theorem Known.rebase {P : I → List ℕ} {R : ∀ i, Row (α i)} (h : Known s P)
    (k : Known s R) : Known s (fun i => Time.rebase (P i) (R i)) :=
  k.fst.pair ((k.snd.fst.image _ (fun {_ _ _} d {_} m _ => (h.pull d).shift m)).pair
    (k.snd.snd.image _ (fun {_ _ _} d {_} m _ => (h.pull d).shift m)))

theorem Known.emit {L : ∀ i, Table (β i)} (h : Known s L) (F : ∀ i, β i → System (α i))
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {x : ∀ j, β (f j)}, Known t x → Known t (fun j => F (f j) (x j))) :
    Known s (fun i => Time.emit (F i) (L i)) := by
  unfold Time.emit
  apply h.biUnion
  intro J t f d x k _
  apply (body d k.snd).image
  intro K w u r y m _
  exact (k.fst.pull r).rebase m

theorem Known.root {j : ∀ i, Option (α i)} (h : Known s j) :
    Known s (fun i => LP.root (j i)) := (Known.nil s (fun _ => ℕ)).pair h

theorem Known.child {x : ∀ i, Col (α i)} (k : Known s a) (h : Known s x) :
    Known s (fun i => LP.child (a i) (x i)) := (k.cons h.fst).pair h.snd

theorem Known.terminal (h : Known s V) : Known s (fun i => LP.terminal (V i)) := by
  have A := h.image (fun _ x => LP.root (Option.some x))
    (fun {_ _ _} _ {_} k _ => k.some.root)
  have f := Known.bool s false
  unfold LP.terminal
  apply (f.pair (A.pair (Known.none s α).root.singleton)).insert
  apply h.image
  intro J t u d x k _
  exact (Known.bool _ false).pair ((Known.empty _ _).pair k.some.root.singleton)

theorem Known.keep {D : ∀ i, Fin (a i) → Finset (α i)} {j : ∀ i, Option (α i)}
    {m : ∀ i, Fin (a i)} (h : Known s D) (q : Known s j) (k : Known s m) :
    Truth s (fun i => LP.keep (D i) (j i) (m i)) := by
  have V := (h.lookup k).image (fun _ => Option.some) (fun {_ _ _} _ {_} x _ => x.some)
  apply (q.mem V).not.congr
  intro i
  cases j i <;> simp [LP.keep]

theorem Known.children {D : ∀ i, Fin (a i) → Finset (α i)} {j : ∀ i, Option (α i)}
    (h : Known s D) (q : Known s j) : Known s (fun i => LP.children (D i) (j i)) := by
  unfold LP.children
  apply Known.image
  · apply h.domain.filter
    intro J t u d x m _
    exact (h.pull d).keep (q.pull d) m
  · intro J t u d x m _
    exact m.finVal.child (q.root.pull d)

variable [∀ i, Fintype (α i)]

theorem Known.link {D : ∀ i, Fin (a i) → Finset (α i)}
    (v : Known s (fun i => (univ : Finset (α i)))) (b : Known s e) (h : Known s D) :
    Known s (fun i => LP.link (e i) (D i)) := by
  unfold LP.link
  apply Known.ite b.isTrue
  · apply (h.domain.univProd v.univOption).image
    intro J t u d x m _
    exact (Known.bool _ true).pair (m.snd.root.singleton.pair (m.fst.finVal.child m.snd.root).singleton)
  · apply v.univOption.image
    intro J t u d x m _
    exact (Known.bool _ true).pair (m.root.singleton.pair ((h.pull d).children m))

theorem Known.restore {R : ∀ i, Header (α i)} (v : Known s (fun i => (univ : Finset (α i))))
    (h : Known s R) : Known s (fun i => Time.restore (R i)) := by
  apply v.link h.fst
  apply (h.snd.length.univFin h.snd.short.length).tabulate
  intro J t f d x m
  exact (h.snd.pull d).get m.finVal (fun j => (x j).isLt)

theorem Prepared.compile {T : ∀ i, Tree (α i) Unit}
    (h : Prepared s T) (v : Known s (fun i => (univ : Finset (α i)))) :
    Known s (fun i => LP.compile (T i)) := by
  have H := h.known.fst.emit (fun _ => Time.restore)
    (fun {_ _ _} d {_} k => (v.pull d).restore k)
  have L := h.known.snd.emit (fun _ t => LP.terminal t.1)
    (fun {_ _ _} _ {_} k => k.fst.terminal)
  exact (H.union L).congr (fun _ => emitted _)

end Lemmata.PerfectComm.StabGen.Time
