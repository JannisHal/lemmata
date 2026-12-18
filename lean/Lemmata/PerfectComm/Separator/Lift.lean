module

public import Lemmata.PerfectComm.Separator.Symmetry
public import Lemmata.PerfectComm.Separator.Holes
public import Mathlib.Data.Fintype.Sum

@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical
variable {V A : Type} {G : SimpleGraph V} {s : Survey G A} {B : Set A}

/-- The extension restricted to a symmetric set of positions. -/
structure Fits (s : Survey G A) (B : Set A) (F : SimpleGraph (V ⊕ B)) : Prop where
  old : ∀ a b, F.Adj (.inl a) (.inl b) ↔ G.Adj a b
  vis : ∀ a (i : B), F.Adj (.inl a) (.inr i) ↔ a ∈ s.L i
  pair : ∀ i j : B, i ≠ j → (F.Adj (.inr i) (.inr j) ↔ s.e i j)

lemma fits_exists (sym : ∀ i ∈ B, ∀ j ∈ B, s.e i j ↔ s.e j i) :
    ∃ F, Fits s B F := by
  let r : V ⊕ B → V ⊕ B → Prop
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr i | .inr i, .inl a => a ∈ s.L i
    | .inr i, .inr j => i ≠ j ∧ s.e i j
  refine ⟨⟨r,⟨?_⟩,⟨?_⟩⟩,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun i j ne => and_iff_right ne⟩
  · rintro (a|i) (b|j) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact ⟨Ne.symm h.1,(sym _ i.property _ j.property).mp h.2⟩
  · rintro (x|i) h
    · exact (show G.Adj x x from h).ne rfl
    · exact h.1 rfl

variable {F : SimpleGraph (V ⊕ B)}

lemma Fits.dual (f : Fits s B F) : Fits s.dual B Fᶜ := by
  constructor
  · intro a b; simp [SimpleGraph.compl_adj,f.old]
  · intro a i; simp [SimpleGraph.compl_adj,f.vis,Survey.dual]
  · intro i j ne; simp [SimpleGraph.compl_adj,ne,f.pair _ _ ne,Survey.dual]

/-- All the uses of the strong perfect graph theorem and Roussel–Rubio
are isolated in the proof of this extension principle. -/
def ExtensionPrinciple := ∀ {V A : Type} [Finite V] [Finite A] {G : SimpleGraph V}
    {s : Survey G A} {B : Set A} {F : SimpleGraph (V ⊕ B)}, Perfect G → Fits s B F → Perfect F

lemma Fits.volume [Finite V] [Finite A] (f : Fits s B F) (perf : Perfect F)
    {k l : ℕ} (a : ∀ H ⊆ B, Hom s H → H.ncard ≤ k)
    (b : ∀ H ⊆ B, Hom s.dual H → H.ncard ≤ l) : B.ncard ≤ k*l := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite B
  let i : B → V ⊕ B := Sum.inr
  have inj : Function.Injective i := Sum.inr_injective
  have tr (D : Set (V ⊕ B)) (sub : D ⊆ Set.range i)
      (q : Survey G A) (r : ∀ x y : B, i x ∈ D → i y ∈ D → x ≠ y → q.e x y)
      (m : ℕ) (u : ∀ H ⊆ B, Hom q H → H.ncard ≤ m) : D.ncard ≤ m := by
    have h := u (Subtype.val '' (i ⁻¹' D)) (fun _ ⟨x,_,e⟩ => e ▸ x.property)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_preimage_of_injective_subset_range inj sub] at h
    apply h
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact r _ _ hx hy (fun e => ne (congrArg Subtype.val e))
  have main := perf.volume (Set.range i) k l
  rw [Set.ncard_range_of_injective inj, Nat.card_coe_set_eq] at main
  refine main (fun D sub cp => tr D sub s (fun x y hx hy ne =>
    (f.pair x y ne).mp (cp hx hy (inj.ne ne))) k a) ?_
  intro D sub st
  have h := b (Subtype.val '' (i ⁻¹' D)) (fun _ ⟨x,_,e⟩ => e ▸ x.property)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_preimage_of_injective_subset_range inj sub] at h
  apply h
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne e
  exact st hx hy ((f.pair x y (fun he => ne (congrArg Subtype.val he))).mpr e)

end Lemmata.PerfectComm.Separator
