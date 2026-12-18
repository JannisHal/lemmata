module

public import Lemmata.PerfectComm.Deterministic.Time.Loops

@[expose] public section

/-! Programs and width certificates for lists, including nested tables. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {A B : Type} [Codec A] [Codec B] {m n : ℕ}

theorem Word.frame_append (L M : List Word) : frame (L ++ M) = frame L ++ frame M := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.cons_append,frame_cons,ih,pair,List.append_assoc]

theorem Codec.enc_append (L M : List A) : enc (L ++ M) = enc L ++ enc M := by
  rw [enc_list,List.map_append,Word.frame_append]; rfl

theorem Codec.enc_flatten (L : List (List A)) :
    enc L.flatten = (L.map enc).flatten := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [enc_append,ih]

theorem Fits.append (h : Fits (x' : Word) n) (g : Fits (y' : Word) m) :
    Fits (x' ++ y') (n+m) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add h.1 g.1,?_⟩
  intro t ht
  rcases List.mem_append.mp ht with l | r
  · exact (h.2 _ l).mono (by omega)
  · exact (g.2 _ r).mono (by omega)

theorem Fits.flatten {L : List Word} (h : Fits (Word.frame L) n) : Fits L.flatten n := by
  have le : L.flatten.length ≤ (Word.frame L).length := by
    induction L with
    | nil => exact le_rfl
    | cons x L ih =>
      rw [List.flatten_cons,List.length_append,Word.frame_cons,Word.pair_len]
      have := ih h.split.2
      omega
  refine ⟨le.trans h.1,?_⟩
  intro t ht
  obtain ⟨x,hx,ht⟩ := List.mem_flatten.mp ht
  exact (h.mem_frame hx).2 t ht

namespace Size

theorem nat {k : ℕ} (h : k < n) : Size k n :=
  Fits.cell ((Bits.nat_small _).mono h.le) (Nat.zero_lt_of_lt h)

theorem bool (b : Bool) {n : ℕ} (hn : 0 < n) : Size b n := by
  cases b
  · exact Fits.cell (Bits.zero _) hn
  · exact Fits.cell (Bits.one _) hn

theorem pair {x : A} {y : B} (h : Size x n) (g : Size y m) : Size (x,y) (n+m+1) :=
  Fits.pair h g

theorem list {L : List A} (h : ∀ t ∈ L, Size t n) : Size L (L.length*(n+1)) := by
  rw [Size,Codec.enc_list,← List.length_map (f:=enc)]
  apply Fits.frame
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact h _ hx

theorem length {L : List A} (h : Size L n) : L.length ≤ n :=
  (List.length_map (f:=enc) (as:=L)).symm.le.trans ((Word.frame_ge _).trans h.1)

theorem mem {L : List A} {x : A} (h : Size L n) (hx : x ∈ L) : Size x n :=
  Fits.mem_frame (L:=L.map enc) h (List.mem_map_of_mem hx)

end Size

variable {L M : ∀ i, List (α i)}

theorem Short.length (h : Short s L) : Small s (fun i => (L i).length) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => Size.length (L:=L i) (hc i)⟩

theorem Short.mem (h : Short s L) (hx : ∀ i, u i ∈ L i) : Short s u := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => Size.mem (hc i) (hx i)⟩

theorem Known.nil (s : World I) (α : I → Type) [∀ i, Codec (α i)] :
    Known s (fun i => ([] : List (α i))) := Seen.blank s

theorem Known.cons (h : Known s u) (g : Known s L) :
    Known s (fun i => u i :: L i) := h.seen.pair g.seen

theorem Known.singletonList (h : Known s u) : Known s (fun i => [u i]) :=
  h.cons (Known.nil _ _)

theorem Known.append (h : Known s L) (g : Known s M) :
    Known s (fun i => L i ++ M i) := by
  obtain ⟨c,hc⟩ := h.short
  obtain ⟨d,hd⟩ := g.short
  apply (h.pair g).atom .append
  · exact Short.of_small ((Small.budget s c).add (Small.budget s d))
      (fun i => by rw [Size,Codec.enc_append]; exact (hc i).append (hd i))
  · intro i
    simp [Op.eval,Codec.enc_append]

theorem Known.flatten {N : ∀ i, List (List (α i))} (h : Known s N) :
    Known s (fun i => (N i).flatten) := by
  obtain ⟨c,hc⟩ := h.short
  apply h.atom .flatten
  · exact ⟨c,fun i => by simpa only [Codec.enc_flatten] using Fits.flatten (L:=(N i).map enc) (hc i)⟩
  · intro i
    simp [Op.eval,Codec.enc_flatten]

theorem Known.length (h : Known s L) : Known s (fun i => (L i).length) :=
  h.atom .len (Short.nat h.short.length) (fun i => by simp [Op.eval])

theorem Known.get (h : Known s L) (k : Known s a) (lt : ∀ i, a i < (L i).length) :
    Known s (fun i => (L i)[a i]'(lt i)) :=
  (h.pair k).atom .index (h.short.mem (fun i => List.getElem_mem (lt i)))
    (fun i => by simp [Op.eval,List.getElem?_map,List.getElem?_eq_getElem (lt i)])

theorem Known.range (h : Known s a) (n : Small s a) : Known s (fun i => List.range (a i)) := by
  apply h.atom .range
  · apply Short.of_small (n.mul (n.add (Small.const _ 1)))
    intro i
    simpa only [List.length_range] using
      Size.list (L:=List.range (a i)) (n:=a i) (fun _ hx => Size.nat (List.mem_range.mp hx))
  · intro i; simp [Op.eval]

theorem Known.listSum {R : I → List ℝ} (h : Known s R) : Known s (fun i => (R i).sum) := by
  obtain ⟨c,hc⟩ := h.short
  apply h.atom .sum
  · apply Short.real (h.short.length.mul ((Small.budget s c).add (Small.const _ 1)))
    intro i
    exact Bits.list_sum (fun x hx => Fits.of_cell (Size.mem (hc i) hx))
  · intro i
    simp [Op.eval,Function.comp_def]

theorem Known.listFilter (h : Known s L) (P : ∀ i, α i → Bool)
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ L (f j)) →
      Known t (fun j => P (f j) (u j))) :
    Known s (fun i => (L i).filter (P i)) := by
  have aux := h.map (fun i u => if P i u then [u] else [])
    (fun {_ _ _} r {_} g m => Known.ite (test r g m).isTrue g.singletonList (Known.nil _ _))
  apply aux.flatten.congr
  intro i
  induction L i with
  | nil => rfl
  | cons x l ih => cases e : P i x <;> simp [e,ih]

end Lemmata.PerfectComm.StabGen.Time
