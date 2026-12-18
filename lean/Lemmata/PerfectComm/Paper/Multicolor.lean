module

public import Lemmata.PerfectComm.Multi.Slots

@[expose] public section

/-! Local perfection and replication on the distinct sampled vertices.
A marked edge only invalidates a sample when both ends are in X. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored Lemmata.PerfectComm.Multi
variable {α : Type} {G E : SimpleGraph α} {X S : Finset α} {m : ℕ} {d : α → ℕ}

/-- Only the induced graph on X needs to be perfect. -/
abbrev PerfectOn (G : SimpleGraph α) (X : Finset α) :=
  Perfect (G.induce (X : Set α))

theorem perfect_on (pg : Perfect G) (X : Finset α) : PerfectOn G X := by
  intro U k bound
  let f : ↥(X : Set α) → α := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  have cap (K : Finset α) (sub : K ⊆ U.image f) (cl : G.IsClique (K : Set α)) :
      K.card ≤ k := by
    let T := U.filter fun x => f x ∈ K
    have eq : T.image f = K := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hy).2
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
        exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
    rw [← eq,card_image_of_injective _ inj]
    apply bound T (filter_subset ..)
    intro x hx y hy ne
    exact cl (mem_filter.mp hx).2 (mem_filter.mp hy).2 (inj.ne ne)
  obtain ⟨c,range,proper⟩ := pg _ k cap
  exact ⟨fun x => c (f x),fun x hx => range _ (mem_image_of_mem f hx),
    fun x hx y hy => proper _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)⟩

/-- An induced sample has all the requested distinct colors, and repeated
draws require no extra colors. -/
theorem local_multicoloring (pg : PerfectOn G X)
    (cap : ∀ K ⊆ S ∩ X, G.IsClique (K : Set α) → (∑ x ∈ K, d x) ≤ m) :
    ∃ A : Palette α m, (∀ i, A i ⊆ S ∩ X ∧ G.IsIndepSet (A i : Set α)) ∧
      ∀ x ∈ S ∩ X, count A x = d x := by
  let f : ↥(X : Set α) → α := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  let u (x : ↥(X : Set α)) := if f x ∈ S then d (f x) else 0
  have h : Load (G.induce (X : Set α)) u m := by
    intro K cl
    let B := K.filter fun x => f x ∈ S
    unfold u
    rw [← sum_filter]
    change (∑ x ∈ B, d (f x)) ≤ m
    rw [← sum_image (inj.injOn)]
    apply cap
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      exact mem_inter.mpr ⟨(mem_filter.mp hx).2,x.property⟩
    · intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact cl (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun e => ne (congrArg f e))
  obtain ⟨C,stable,load⟩ := pg.weighted h
  let A (i : Fin m) := (C i.val).image f ∩ S
  refine ⟨A,?_,?_⟩
  · intro i
    constructor
    · intro v hv
      obtain ⟨p,s⟩ := mem_inter.mp hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp p
      exact mem_inter.mpr ⟨s,x.property⟩
    · intro x hx y hy ne
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hy).1
      exact stable _ (mem_range.mpr i.isLt) hu hv (fun e => ne (congrArg f e))
  · intro x hx
    obtain ⟨xs,xx⟩ := mem_inter.mp hx
    let z : ↥(X : Set α) := ⟨x,xx⟩
    have eq (i : Fin m) : x ∈ A i ↔ z ∈ C i.val := by
      unfold A
      rw [mem_inter,and_iff_left xs]
      change f z ∈ (C i.val).image f ↔ _
      refine ⟨?_,fun h => mem_image_of_mem f h⟩
      intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact inj e ▸ hy
    have hu : d x = ∑ i : Fin m, bit (z ∈ C i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => bit (z ∈ C i)),← load]
      exact (ite_eq_left (show f z ∈ S from xs)).symm
    rw [hu,count]
    exact sum_congr rfl fun i _ => congrArg bit (propext (eq i))

def ClearOn (E : SimpleGraph α) (X S : Finset α) :=
  E.IsIndepSet (↑(S ∩ X) : Set α)

def RequestBound (G E : SimpleGraph α) (X : Finset α) (d : α → ℕ) (m : ℕ) :=
  ∀ K ⊆ X, G.IsClique (K : Set α) → E.IsIndepSet (K : Set α) → (∑ x ∈ K, d x) ≤ m

theorem feasible_sample (pg : PerfectOn G X) (cap : RequestBound G E X d m)
    (clear : ClearOn E X S) : feasible G d X (fun _ : Fin m => X) S := by
  obtain ⟨A,good,val⟩ := local_multicoloring (d:=d) (S:=S) (m:=m) pg
    (fun K sub cl => cap K (sub.trans inter_subset_right) cl
      (fun _ hx _ hy => clear (sub hx) (sub hy)))
  exact ⟨A,fun i => (good i).2,fun i => (good i).1.trans inter_subset_right,
    fun x hx => (val x hx).ge⟩

end Lemmata.PerfectComm.Paper
