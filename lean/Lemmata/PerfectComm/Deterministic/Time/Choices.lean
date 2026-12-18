module

public import Lemmata.PerfectComm.Deterministic.Time.Functions
public import Lemmata.PerfectComm.Deterministic.Tree

@[expose] public section

/-! Generating the bounded-size subset tables and ordering messages. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {S T : ∀ i, Finset (α i)} {F : ∀ i, α i → β i}

variable {A : Type} [Codec A] {m n : ℕ}

theorem Size.subset {U V : Finset A} (h : Size U n) (sub : V ⊆ U) : Size V (n*(n+1)) :=
  (Size.set (S:=V) (n:=n) (fun _ hx => Size.of_mem h (sub hx))).mono
    (Nat.mul_le_mul_right _ ((card_le_card sub).trans (Size.card h)))

theorem Size.univ [Fintype A] (h : Size (Finset.univ : Finset A) n) (V : Finset A) :
    Size V (n*(n+1)) := Size.subset h (subset_univ _)

theorem Size.choices {U : Finset A} (h : Size U n) (m : ℕ) :
    Size (StabGen.choices U m) ((U.card+1)^m*(n*(n+1)+1)) :=
  (Size.set (S:=StabGen.choices U m) (n:=n*(n+1))
    (fun _ hx => Size.subset h (mem_choices.mp hx).1)).mono
    (Nat.mul_le_mul_right _ (choices_size _ _))

theorem nth_eq (S : Finset A) (i : Fin S.card) :
    Tree.nth S i = (elems S)[i.val]'(by simp) := by
  let _ : LinearOrder A := Labels.order
  exact S.orderEmbOfFin_apply rfl i

theorem least_eq (S : Finset A) (h : S.Nonempty) :
    least S h = Tree.nth S ⟨0,card_pos.mpr h⟩ := by
  let _ : LinearOrder A := Labels.order
  exact (orderEmbOfFin_zero (s:=S) rfl (card_pos.mpr h)).symm

namespace Known

theorem nth (h : Known s S) {k : ∀ i, Fin (S i).card} (g : Known s k) :
    Known s (fun i => Tree.nth (S i) (k i)) :=
  (h.elems.get g.finVal (fun i => by simp)).congr
    (fun i => (nth_eq _ _).symm)

theorem least (h : Known s S) (ne : ∀ i, (S i).Nonempty) :
    Known s (fun i => StabGen.least (S i) (ne i)) :=
  (h.nth ((Known.nat s 0).fin (fun i => card_pos.mpr (ne i)))).congr
    (fun _ => (least_eq _ _).symm)

theorem lex (h : Known s u) : Known s (fun i => toLex (u i)) := h

theorem unlex {u : ∀ i, Lex (α i)} (h : Known s u) : Known s (fun i => ofLex (u i)) := h

theorem choices (h : Known s S) (k : Known s a) (n : Small s a)
    (bound : Small s (fun i => ((S i).card+1)^(a i))) :
    Known s (fun i => StabGen.choices (S i) (a i)) := by
  apply Known.iterate (fun i j => StabGen.choices (S i) j) k n
  · exact (Known.empty s α).singleton
  · obtain ⟨c,hc⟩ := h.short
    have B := Small.budget s c
    obtain ⟨d,hd⟩ := bound.mul ((B.mul (B.add (Small.const _ 1))).add (Small.const _ 1))
    refine ⟨d,fun i j hj => (Size.choices (U:=S i) (hc i) j).mono (le_trans ?_ (hd i))⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hj.le)
  · intro J t f r j _ _ prev
    have step := ((h.pull r).product prev).image (fun _ z => Insert.insert z.1 z.2)
      (fun {_ _ _} _ {_} k _ => k.fst.insert k.snd)
    exact prev.union step

theorem choicesConst (h : Known s S) (k : ℕ) :
    Known s (fun i => StabGen.choices (S i) k) :=
  h.choices (Known.nat _ k) (Small.const _ k) ((h.short.card.add (Small.const _ 1)).pow _)

end Known
variable {B : Type} [Codec B] [Fintype A] [Fintype B]

def functional (Z : Finset (A × B)) : Prop :=
  ∀ x ∈ (univ : Finset A), ∃ y ∈ (univ : Finset B),
    (x,y) ∈ Z ∧ ∀ z ∈ (univ : Finset B), (x,z) ∈ Z → z = y

omit [Codec A] [Codec B] in
theorem all_tab [DecidableEq A] :
    (choices (univ : Finset (A × B)) (Fintype.card A)).filter functional =
      (univ : Finset (A → B)).image tab := by
  ext Z
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨_,h⟩
    choose d _ hd using fun x => h x (mem_univ _)
    refine ⟨d,mem_univ _,?_⟩
    ext ⟨x,y⟩
    rw [mem_tab]
    exact ⟨fun e => (show y = d x from e).symm ▸ (hd x).1,
      fun m => (hd x).2 y (mem_univ _) m⟩
  · rintro ⟨d,_,rfl⟩
    refine ⟨mem_choices.mpr ⟨subset_univ _,(card_tab _).le⟩,?_⟩
    exact fun x _ => ⟨d x,mem_univ _,by simp,fun _ _ m => mem_tab.mp m⟩

theorem Known.univFun [∀ i, DecidableEq (α i)] [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (h : Known s (fun i => (univ : Finset (α i))))
    (g : Known s (fun i => (univ : Finset (β i))))
    (size : Small s (fun i => (Fintype.card (α i)*Fintype.card (β i)+1)^Fintype.card (α i))) :
    Known s (fun i => (univ : Finset (α i → β i))) := by
  have C := (h.univProd g).choices h.fcard h.bound
    (by simpa only [card_univ,Fintype.card_prod] using size)
  have ok : Known s (fun i => (StabGen.choices (univ : Finset (α i × β i))
      (Fintype.card (α i))).filter functional) := by
    apply C.filter
    intro J t f r Z k _
    unfold functional
    apply (h.pull r).all
    intro K w j d x kx _
    apply (g.pull (d.trans r)).any
    intro L q u e y ky _
    apply Truth.and (((kx.pull e).pair ky).mem (k.pull (e.trans d)))
    apply (g.pull (e.trans (d.trans r))).all
    intro M p v l z kz _
    exact ((((kx.pull (l.trans e)).pair kz).mem (k.pull (l.trans (e.trans d))))).imp
      (kz.eq (ky.pull l))
  apply ok.code
  intro i
  rw [all_tab]
  exact Codec.enc_image (fun _ => rfl)

end Lemmata.PerfectComm.StabGen.Time
