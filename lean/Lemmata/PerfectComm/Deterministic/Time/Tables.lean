module

public import Lemmata.PerfectComm.Deterministic.Time.Sets

@[expose] public section

/-! Bounded quantifiers, finite universes and table lookup. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {S T : ∀ i, Finset (α i)} {F : ∀ i, α i → β i}

theorem Codec.enc_image {A B : Type} [Codec A] [Codec B] [DecidableEq B] {V : Finset A}
    {d : A → B} (h : ∀ x, enc (d x) = enc x) : enc (V.image d) = enc V := by
  simp only [enc_set,image_image,Function.comp_def,h]

theorem Codec.enc_singleton {A : Type} [Codec A] (x : A) :
    enc ({x} : Finset A) = Word.pair (enc x) [] := by
  simp [Codec.enc_set,Word.table]

namespace Known

theorem any (h : Known s S) (P : ∀ i, α i → Prop)
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Truth t (fun j => P (f j) (u j))) :
    Truth s (fun i => ∃ x ∈ S i, P i x) :=
  (h.filter P test).nonempty.congr (fun _ => by simp [Finset.Nonempty])

theorem all (h : Known s S) (P : ∀ i, α i → Prop)
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ S (f j)) →
      Truth t (fun j => P (f j) (u j))) :
    Truth s (fun i => ∀ x ∈ S i, P i x) :=
  (h.any (fun i x => ¬P i x) (fun {_ _ _} r {_} g m => (test r g m).not)).not.congr
    (fun _ => by simp)

theorem mem (h : Known s u) (g : Known s S) : Truth s (fun i => u i ∈ S i) :=
  (g.any (fun i x => x = u i) (fun {_ _ _} r {_} k _ => k.eq (h.pull r))).congr
    (fun _ => by simp)

theorem subset (h : Known s S) (g : Known s T) : Truth s (fun i => S i ⊆ T i) :=
  (h.all (fun i x => x ∈ T i) (fun {_ _ _} r {_} k _ => k.mem (g.pull r))).congr
    (fun _ => by simp [Finset.subset_iff])

theorem disjoint (h : Known s S) (g : Known s T) : Truth s (fun i => Disjoint (S i) (T i)) :=
  (h.all (fun i x => x ∉ T i) (fun {_ _ _} r {_} k _ => (k.mem (g.pull r)).not)).congr
    (fun _ => by simp [Finset.disjoint_left])

theorem inter [∀ i, DecidableEq (α i)] (h : Known s S) (g : Known s T) :
    Known s (fun i => S i ∩ T i) :=
  (h.filter (fun i x => x ∈ T i) (fun {_ _ _} r {_} k _ => k.mem (g.pull r))).congr
    (fun _ => by ext; simp)

theorem diff [∀ i, DecidableEq (α i)] (h : Known s S) (g : Known s T) :
    Known s (fun i => S i \ T i) :=
  (h.filter (fun i x => x ∉ T i) (fun {_ _ _} r {_} k _ => (k.mem (g.pull r)).not)).congr
    (fun _ => by ext; simp)

theorem erase [∀ i, DecidableEq (α i)] (h : Known s S) (g : Known s u) :
    Known s (fun i => (S i).erase (u i)) :=
  (h.diff g.singleton).congr (fun _ => by ext; simp [and_comm])

theorem of_singleton (h : Known s (fun i => ({u i} : Finset (α i)))) : Known s u :=
  Seen.left (y:=fun _ => []) (h.seen.congr (fun _ => Codec.enc_singleton _))

theorem unique (h : Known s S) (m : ∀ i, u i ∈ S i) (eq : ∀ i x, x ∈ S i → x = u i) :
    Known s u := by
  apply Known.of_singleton
  apply h.congr
  intro i
  ext x
  rw [mem_singleton]
  exact ⟨eq i x,fun e => e.symm ▸ m i⟩

theorem attach (h : Known s S) : Known s (fun i => (S i).attach) := by
  apply h.code
  intro i
  exact (show enc ((S i).attach.image Subtype.val) = enc (S i) by rw [attach_image_val]).symm.trans
    (Codec.enc_image (fun _ => rfl))

theorem product {B : ∀ i, Finset (β i)} (h : Known s S) (g : Known s B) :
    Known s (fun i => S i ×ˢ B i) := by
  have aux := h.biUnion (fun i x => (B i).image fun y => (x,y))
    (fun {_ _ f} r {x} k _ => (g.pull r).image (fun j y => (x j,y))
      (fun {_ _ _} d {_} m _ => (k.pull d).pair m))
  apply aux.congr
  intro i
  ext ⟨x,y⟩
  simp

theorem univFin (h : Known s a) (n : Small s a) :
    Known s (fun i => (univ : Finset (Fin (a i)))) := by
  apply (h.rangeSet n).code
  intro i
  have eq : (univ : Finset (Fin (a i))).image Fin.val = Finset.range (a i) := by
    ext x
    simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨v,e⟩ => e ▸ v.isLt,fun k => ⟨⟨x,k⟩,rfl⟩⟩
  rw [← eq]
  exact Codec.enc_image (fun _ => rfl)

theorem univBool (s : World I) : Known s (fun _ => (univ : Finset Bool)) := by
  apply ((Known.bool s true).insert (Known.bool s false).singleton).congr
  intro i
  ext x
  cases x <;> simp

theorem univProd [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (h : Known s (fun i => (univ : Finset (α i))))
    (g : Known s (fun i => (univ : Finset (β i)))) :
    Known s (fun i => (univ : Finset (α i × β i))) :=
  (h.product g).congr (fun _ => univ_product_univ)

theorem fcard [∀ i, Fintype (α i)] (h : Known s (fun i => (univ : Finset (α i)))) :
    Known s (fun i => Fintype.card (α i)) :=
  h.card.congr (fun _ => card_univ)

theorem bound [∀ i, Fintype (α i)] (h : Known s (fun i => (univ : Finset (α i)))) :
    Small s (fun i => Fintype.card (α i)) := by
  simpa only [card_univ] using h.short.card

theorem none (s : World I) (α : I → Type) [∀ i, Codec (α i)] :
    Known s (fun i => (Option.none : Option (α i))) := Seen.blank s

theorem some (h : Known s u) : Known s (fun i => Option.some (u i)) := by
  obtain ⟨c,hc⟩ := h.short
  apply h.atom .wrap _ (fun _ => rfl)
  apply Short.of_small ((Small.const s 1).add (Small.budget s c))
  exact fun i => (Fits.cell (Bits.zero 1) (by decide)).append (hc i)

theorem of_some (h : Known s (fun i => Option.some (u i))) : Known s u := by
  obtain ⟨c,hc⟩ := h.short
  apply h.atom .tail _ (fun _ => rfl)
  refine ⟨c,fun i => ?_⟩
  change ∀ i, Fits (0 :: enc (u i)) (budget s c i) at hc
  exact ⟨(Nat.le_succ _).trans (hc i).1,fun _ m => (hc i).2 _ (List.mem_cons_of_mem _ m)⟩

theorem univOption [∀ i, Fintype (α i)] (h : Known s (fun i => (univ : Finset (α i)))) :
    Known s (fun i => (univ : Finset (Option (α i)))) := by
  have aux := h.image (fun _ x => Option.some x) (fun {_ _ _} _ {_} k _ => k.some)
  apply ((none s α).insert aux).congr
  intro i
  ext x
  cases x <;> simp

end Known
end Lemmata.PerfectComm.StabGen.Time
