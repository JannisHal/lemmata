module

public import Lemmata.PerfectComm.Deterministic.Time.TraceSize
public import Lemmata.PerfectComm.Deterministic.Time.Search

@[expose] public section

/-! Generating the two tables by joins on leaf records. The same
program executes at every leaf. A bound on the number of nodes of a
composite tree also bounds the nodes of each constituent call. -/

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

def Prepared (s : World I) {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
    (T : ∀ i, Tree (α i) (β i)) : Prop :=
  Known s (fun i => (T i).records)

def Few (s : World I) {α β : I → Type} (T : ∀ i, Tree (α i) (β i)) :=
  Small s (fun i => (T i).nodes)

omit [∀ i, Codec (α i)] [∀ i, Codec (β i)] [∀ i, Codec (γ i)] in
section

theorem Few.small (h : Few s T) : Small s (fun i => (T i).nodes) := h

theorem Few.pull (h : Few s T) (r : Refines t s f) : Few t (fun j => T (f j)) :=
  h.small.pull r

theorem Few.before (h : Few s (fun i => (T i).bind (F i))) : Few s T :=
  h.small.mono (fun _ => nodes_le_bind ..)

theorem Few.part (h : Few s (fun i => (T i).bind (F i)))
    {x : ∀ i, List ℕ × Leaf (α i) (β i)} (m : ∀ i, x i ∈ (T i).tips) :
    Few s (fun i => F i (x i).2.1 (x i).2.2) :=
  h.small.mono (fun i => nodes_part _ _ (m i))

theorem Few.mono {T' : ∀ i, Tree (α i) (γ i)} (h : Few s T)
    (le : ∀ i, (T' i).nodes ≤ (T i).nodes) : Few s T' := h.small.mono le

theorem Few.congr {T' : ∀ i, Tree (α i) (β i)} (h : Few s T)
    (eq : ∀ i, T i = T' i) : Few s T' := funext eq ▸ h

theorem Few.map (h : Few s T) (H : ∀ i, Finset (α i) → β i → γ i) :
    Few s (fun i => (T i).bind fun U v => Tree.done U (H i U v)) :=
  h.mono (fun _ => (nodes_map ..).le)

end

theorem Known.finRange (h : Known s a) (n : Small s a) :
    Known s (fun i => List.finRange (a i)) := by
  apply (h.range n).code
  intro i
  have eq : (List.finRange (a i)).map Fin.val = List.range (a i) := by
    apply List.ext_getElem <;> simp
  rw [← eq,Codec.enc_list,Codec.enc_list,List.map_map]
  rfl

theorem Known.ofFn {E : ∀ i, Fin (a i) → α i} (h : Known s E) :
    Known s (fun i => List.ofFn (E i)) := by
  have k : Known s a := h.domain.fcard.congr (fun _ => Fintype.card_fin _)
  have n : Small s a := by simpa using h.domain.bound
  exact ((k.finRange n).map E (fun {_ _ _} d {_} m _ => (h.pull d).lookup m)).congr
    (fun _ => List.ofFn_eq_map.symm)

theorem Known.shift {P : I → List ℕ} {Z : ∀ i, List ℕ × α i} (p : Known s P)
    (k : Known s Z) : Known s (fun i => Tree.shift (P i) (Z i)) :=
  (p.append k.fst).pair k.snd

theorem Known.branches {L : ∀ i, Fin (a i) → Table (β i)}
    (h : Known s (fun i => (univ : Finset (Fin (a i)))))
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, Fin (a (f j))}, Known t u → Known t (fun j => L (f j) (u j))) :
    Known s (fun i => Tree.branch (L i)) := by
  unfold Tree.branch
  apply h.biUnion
  intro J t f d x k _
  apply (body d k).image
  intro K w u r y m _
  exact (k.finVal.singletonList.pull r).shift m

theorem Known.plug {L : ∀ i, Table (Leaf (α i) (β i))}
    {H : ∀ i, Finset (α i) → β i → Table (γ i)} (h : Known s L)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, List ℕ × Leaf (α (f j)) (β (f j))}, Known t u → (∀ j, u j ∈ L (f j)) →
      Known t (fun j => H (f j) (u j).2.1 (u j).2.2)) :
    Known s (fun i => Tree.plug (L i) (H i)) := by
  unfold Tree.plug
  apply h.biUnion
  intro J t f d x k m
  apply (body d k m).image
  intro K w u r y l _
  exact (k.fst.pull r).shift l

namespace Prepared

theorem known (h : Prepared s T) : Known s (fun i => (T i).records) := h

theorem congr {T' : ∀ i, Tree (α i) (β i)} (h : Prepared s T)
    (eq : ∀ i, T i = T' i) : Prepared s T' := funext eq ▸ h

theorem pull (h : Prepared s T) (d : Refines t s f) : Prepared t (fun j => T (f j)) :=
  h.known.pull d

theorem done (k : Known s V) (x : Known s v) :
    Prepared s (fun i => Tree.done (V i) (v i)) :=
  (Known.empty s _).pair (((Known.nil s (fun _ => ℕ)).pair (k.pair x)).singleton)

theorem ask {E : ∀ i, Fin (a i) → Finset (α i)}
    {C : ∀ i, Fin (a i) → Tree (α i) (β i)}
    (b : Known s e) (l : Known s E)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, Fin (a (f j))}, Known t u → Prepared t (fun j => C (f j) (u j))) :
    Prepared s (fun i => Tree.ask (e i) (a i) (E i) (C i)) := by
  have root := (Known.nil s (fun _ => ℕ)).pair (b.pair l.ofFn)
  unfold Prepared records
  simp only [heads,tips]
  apply Known.pair
  · apply root.insert
    exact l.domain.branches (fun {_ _ _} d {_} k => (body d k).known.fst)
  · exact l.domain.branches (fun {_ _ _} d {_} k => (body d k).known.snd)

theorem send {L : ∀ i, Finset (β i)} {D : ∀ i, β i → Finset (α i)}
    (k : Known s V) (b : Known s e) (l : Known s L)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, β (f j)}, Known t u → (∀ j, u j ∈ L (f j)) →
      Known t (fun j => D (f j) (u j))) :
    Prepared s (fun i => Tree.send (V i) (e i) (L i) (D i)) := by
  have E := (l.card.univFin l.short.card).tabulate (fun i j => D i (Tree.nth (L i) j))
    (fun {_ _ _} d {_} m => body d ((l.pull d).nth m) (fun _ => nth_mem ..))
  apply ask b E
  intro J t f d x m
  exact done ((k.pull d).diff ((E.pull d).lookup m)) ((l.pull d).nth m)

theorem bind (h : Prepared s T)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {x : ∀ j, List ℕ × Leaf (α (f j)) (β (f j))}, Known t x →
      (∀ j, x j ∈ (T (f j)).tips) → Prepared t (fun j => F (f j) (x j).2.1 (x j).2.2)) :
    Prepared s (fun i => (T i).bind (F i)) := by
  unfold Prepared records
  simp only [heads_bind,tips_bind]
  apply Known.pair
  · apply h.known.fst.union
    exact h.known.snd.plug (fun {_ _ _} d {_} k m => (body d k m).known.fst)
  · exact h.known.snd.plug (fun {_ _ _} d {_} k m => (body d k m).known.snd)

theorem build (few : Few s (fun i => (T i).bind (F i))) (h : Few s T → Prepared s T)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {x : ∀ j, List ℕ × Leaf (α (f j)) (β (f j))}, Known t x →
      (∀ j, x j ∈ (T (f j)).tips) → Few t (fun j => F (f j) (x j).2.1 (x j).2.2) →
      Prepared t (fun j => F (f j) (x j).2.1 (x j).2.2)) :
    Prepared s (fun i => (T i).bind (F i)) :=
  (h few.before).bind (fun {_ _ _} d {_} k m => body d k m ((few.pull d).part m))

theorem cond (h : Truth s p)
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, p (f j)) → Prepared t (fun j => T (f j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, ¬p (f j)) → Prepared t (fun j => T (f j))) : Prepared s T :=
  Known.cond (u:=fun i => (T i).records) h (fun d e => yes d e) (fun d e => no d e)

theorem ite [∀ i, Decidable (p i)] {T' : ∀ i, Tree (α i) (β i)}
    (h : Truth s p) (x : Prepared s T) (y : Prepared s T') :
    Prepared s (fun i => if p i then T i else T' i) :=
  cond h (fun r g => (x.pull r).congr (fun j => (ite_eq_left (g j)).symm))
    (fun r g => (y.pull r).congr (fun j => (ite_eq_right (g j)).symm))

theorem iterate [∀ i, Fintype (α i)] (v : Known s (fun i => (univ : Finset (α i))))
    (S : ∀ i, ℕ → Tree (α i) (β i)) (n : Known s a) (time : Small s a)
    (few : Few s (fun i => S i (a i)))
    (mono : ∀ i, Monotone fun j => (S i j).nodes)
    (data : Small s b) (size : ∀ i j, j < a i → ∀ e ∈ (S i j).tips, Size e.2.2 (b i))
    (init : Prepared s (fun i => S i 0))
    (step : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {k : J → ℕ}, Known t k → (∀ j, k j < a (f j)) →
      Prepared t (fun j => S (f j) (k j)) → Few t (fun j => S (f j) (k j+1)) →
      Prepared t (fun j => S (f j) (k j+1))) :
    Prepared s (fun i => S i (a i)) := by
  apply Known.iterate (fun i k => (S i k).records) n time init.known
    (v.traceSize (F:=S) few.small data _ (fun i _ h => mono i h.le) size)
  intro J t f d k m l prev
  exact step d m l prev ((few.pull d).mono (fun j => mono _ (l j)))

end Prepared
end Lemmata.PerfectComm.StabGen.Time
