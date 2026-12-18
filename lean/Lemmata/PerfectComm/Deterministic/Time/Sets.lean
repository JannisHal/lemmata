module

public import Lemmata.PerfectComm.Deterministic.Time.Lists

@[expose] public section

/-! A finite set is represented by its canonical enumeration. Sorting is
charged on the entire input, including repetitions, even if the deduplicated
output is small. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {A : Type} [Codec A] {m n : ℕ}

def elems (S : Finset A) : List A :=
  letI : LinearOrder A := LinearOrder.lift' enc Codec.inj
  S.sort (· ≤ ·)

@[simp] theorem mem_elems {S : Finset A} {x : A} : x ∈ elems S ↔ x ∈ S := mem_sort _

@[simp] theorem length_elems (S : Finset A) : (elems S).length = S.card := length_sort _

@[simp] theorem toFinset_elems [DecidableEq A] (S : Finset A) : (elems S).toFinset = S :=
  sort_toFinset _ _

theorem nodup_elems (S : Finset A) : (elems S).Nodup := sort_nodup _ _

theorem enc_elems (S : Finset A) : enc (elems S) = enc S := by
  let _ : LinearOrder A := LinearOrder.lift' enc Codec.inj
  have eq := Finset.map_sort (⟨enc,Codec.inj⟩ : A ↪ Word) S (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl)
  rw [map_eq_image] at eq
  exact congrArg Word.frame eq

theorem Size.set {S : Finset A} (h : ∀ t ∈ S, Size t n) : Size S (S.card*(n+1)) := by
  simpa only [Size,length_elems,enc_elems] using
    Size.list (L:=elems S) (n:=n) (fun _ m => h _ (mem_elems.mp m))

theorem Size.card {S : Finset A} (h : Size S n) : S.card ≤ n := by
  rw [← length_elems]
  apply Size.length
  rwa [Size,enc_elems]

theorem Size.of_mem {S : Finset A} {x : A} (h : Size S n) (hx : x ∈ S) : Size x n :=
  Fits.mem_table (S:=S.image enc) h (mem_image_of_mem enc hx)


variable {S T : ∀ i, Finset (α i)} {F : ∀ i, α i → β i}

theorem Short.card (h : Short s S) : Small s (fun i => (S i).card) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => Size.card (S:=S i) (hc i)⟩

theorem Short.of_mem (h : Short s S) (hx : ∀ i, u i ∈ S i) : Short s u := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => Size.of_mem (hc i) (hx i)⟩

theorem Short.subset (h : Short s S) (sub : ∀ i, T i ⊆ S i) : Short s T := by
  obtain ⟨c,hc⟩ := h
  refine Short.of_small ((Small.budget s c).mul ((Small.budget s c).add (Small.const _ 1)))
    (fun i => (Size.set (S:=T i) (n:=budget s c i) ?_).mono ?_)
  · exact fun _ hx => Size.of_mem (hc i) (sub i hx)
  · exact Nat.mul_le_mul_right _ ((card_le_card (sub i)).trans (Size.card (hc i)))

namespace Known

theorem elems (h : Known s S) : Known s (fun i => Time.elems (S i)) :=
  h.code (fun _ => (enc_elems _).symm)

theorem card (h : Known s S) : Known s (fun i => (S i).card) :=
  h.elems.length.congr (fun _ => length_elems _)

theorem nonempty (h : Known s S) : Truth s (fun i => (S i).Nonempty) :=
  ((Known.nat _ 0).nlt h.card).congr (fun _ => card_pos)

theorem toSet [∀ i, DecidableEq (α i)] {L : ∀ i, List (α i)} (h : Known s L) :
    Known s (fun i => (L i).toFinset) := by
  obtain ⟨c,hc⟩ := h.short
  apply h.atom .sorted
  · apply Short.of_small (h.short.length.mul ((Small.budget s c).add (Small.const _ 1)))
    intro i
    exact (Size.set (S:=(L i).toFinset) (n:=budget s c i)
      (fun _ m => Size.mem (hc i) (List.mem_toFinset.mp m))).mono
        (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
  · intro i
    simp only [Op.eval,Word.unpack,Codec.parse_list,Codec.enc_set]
    apply congrArg Word.table
    ext x
    simp

theorem empty (s : World I) (α : I → Type) [∀ i, Codec (α i)] :
    Known s (fun i => (∅ : Finset (α i))) := by
  simpa using (Known.nil s α).toSet

theorem singleton (h : Known s u) : Known s (fun i => ({u i} : Finset (α i))) := by
  simpa using h.singletonList.toSet

theorem union [∀ i, DecidableEq (α i)] (h : Known s S) (g : Known s T) :
    Known s (fun i => S i ∪ T i) := by
  simpa using (h.elems.append g.elems).toSet

theorem insert [∀ i, DecidableEq (α i)] (h : Known s u) (g : Known s S) :
    Known s (fun i => Insert.insert (u i) (S i)) := by
  simpa using h.singleton.union g

theorem rangeSet (h : Known s a) (n : Small s a) :
    Known s (fun i => Finset.range (a i)) := (h.range n).toSet.congr (fun _ => List.toFinset_range _)

theorem filter (h : Known s S) (P : ∀ i, α i → Prop) [∀ i, DecidablePred (P i)]
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Truth t (fun j => P (f j) (u j))) :
    Known s (fun i => (S i).filter (P i)) := by
  have aux := h.elems.listFilter (fun i x => decide (P i x))
    (fun {_ _ _} r {_} g m => (test r g (fun j => mem_elems.mp (m j))).toBool)
  apply aux.toSet.congr
  intro i
  ext x
  simp

theorem image [∀ i, DecidableEq (β i)] (h : Known s S) (F : ∀ i, α i → β i)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Known t (fun j => F (f j) (u j))) :
    Known s (fun i => (S i).image (F i)) := by
  have aux := h.elems.map F
    (fun {_ _ _} r {_} g m => body r g (fun j => mem_elems.mp (m j)))
  apply aux.toSet.congr
  intro i
  ext x
  simp

theorem biUnion [∀ i, DecidableEq (β i)] (h : Known s S) (F : ∀ i, α i → Finset (β i))
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Known t (fun j => F (f j) (u j))) :
    Known s (fun i => (S i).biUnion (F i)) := by
  have aux := h.elems.map (fun i x => Time.elems (F i x))
    (fun {_ _ _} r {_} g m => (body r g (fun j => mem_elems.mp (m j))).elems)
  apply aux.flatten.toSet.congr
  intro i
  ext x
  simp

theorem sum (h : Known s S) (F : ∀ i, α i → ℝ)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Known t (fun j => F (f j) (u j))) :
    Known s (fun i => ∑ x ∈ S i, F i x) := by
  have aux := h.elems.map F
    (fun {_ _ _} r {_} g m => body r g (fun j => mem_elems.mp (m j)))
  apply aux.listSum.congr
  intro i
  simpa using (List.sum_toFinset (F i) (nodup_elems (S i))).symm

theorem nsum (h : Known s S) (F : ∀ i, α i → ℕ)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Known t (fun j => F (f j) (u j))) :
    Known s (fun i => ∑ x ∈ S i, F i x) :=
  (h.sum (fun i x => (F i x:ℝ)) (fun {_ _ _} r {_} g m => (body r g m).cast)).code
    (fun i => by simp)

end Known
end Lemmata.PerfectComm.StabGen.Time
