module

public import Lemmata.PerfectComm.Separator.Extension
public import Lemmata.PerfectComm.Separator.Lift
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem

/-! Link the auxiliary graph to the kernel-checked strong perfect graph theorem. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
variable {V A : Type} {G : SimpleGraph V} {s : Survey G A} {B : Set A}
  {F : SimpleGraph (V ⊕ B)}

lemma Fits.mimics (f : Fits s B F) : Mimics F (Set.range Sum.inl) := by
  rintro (v|i) out
  · exact (out ⟨_,rfl⟩).elim
  let P (x : V ⊕ B) := {a | F.Adj (.inl a) x}
  let N (x : V ⊕ B) := {a | ¬Fᶜ.Adj (.inl a) x}
  have po (x) (hx : F.Adj (.inr i) x) : Pos (s.q i) (s.T i) (P x) := by
    cases x with
    | inl v =>
      rw [show P (.inl v) = O G v from by ext; simp [P,O,f.old,SimpleGraph.adj_comm]]
      exact s.yes _ _ ((f.vis _ _).mp hx.symm)
    | inr j =>
      rw [show P (.inr j) = s.L j from by ext; simp [P,f.vis]]
      have ne : i ≠ j := fun e => hx.ne (congrArg Sum.inr e)
      exact s.edge _ _ (fun e => ne (Subtype.ext e)) ((f.pair j i ne.symm).mp hx.symm)
  have ne (x) (diff : x ≠ Sum.inr i) (hx : ¬F.Adj (.inr i) x) : Neg (s.q i) (s.T i) (N x) := by
    cases x with
    | inl v =>
      rw [show N (.inl v) = Cl G v from by
        ext a; simp [N,Cl,SimpleGraph.compl_adj,f.old]; grind [SimpleGraph.adj_comm]]
      exact s.no _ _ (fun e => hx ((f.vis _ _).mpr e).symm)
    | inr j =>
      rw [show N (.inr j) = s.L j from by ext; simp [N,SimpleGraph.compl_adj,f.vis]]
      have ij : j ≠ i := fun e => diff (congrArg Sum.inr e)
      exact s.nonedge _ _ (fun e => ij (Subtype.ext e.symm))
        (fun e => hx ((f.pair j i ij).mpr e).symm)
  refine ⟨Sum.inl '' (s.q i).S, Set.image_subset_range _ _,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ adj
    exact (s.q i).stable hv hw ((f.old _ _).mp adj)
  · intro x y z w ix iy iz iw hz hw
    obtain ⟨a,ha,ax,ay,az,aw⟩ := s.ok i (po x ix) (po y iy) (ne z iz hz) (ne w iw hw) _ (.inr rfl)
    exact ⟨_,⟨a,ha,rfl⟩,ax,ay,(not_not.mp az).2,(not_not.mp aw).2⟩

lemma Fits.even [Nonempty V] (f : Fits s B F) (hf : OddHoleFree G) :
    EvenOn F (Set.range Sum.inl) := by
  intro l hl sub
  by_contra no
  have odd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp no)
  have := hl.1
  let a := fun (i : ℕ) => Function.invFun (Sum.inl : V → V ⊕ B) (l[i]?.getD (Sum.inl (Classical.arbitrary _)))
  have eq (i) (hi : i < l.length) : Sum.inl (a i) = l[i] := by
    simp only [a,List.getElem?_eq_getElem hi,Option.getD_some]
    exact Function.invFun_eq (sub _ (List.getElem_mem hi))
  refine hf l.length a (by omega) odd ?_
  intro i j ij jl
  have il := ij.trans jl
  constructor
  · intro e
    have h := congrArg (Sum.inl : V → V ⊕ B) e
    rw [eq i il,eq j jl] at h
    exact Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HoleBasics.hole_ne_of_ne_index hl il jl ij.ne h
  · rw [← f.old,eq i il,eq j jl,hl.2.2 i j il jl,Nat.mod_eq_of_lt (by omega)]
    by_cases h : j+1 = l.length
    · rw [h,Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

lemma perfect_of_chromatic [Finite V]
    (per : ∀ X : Set V, (G.induce X).chromaticNumber = (G.induce X).cliqueNum) : Perfect G := by
  let _ := Fintype.ofFinite V
  intro S k bound
  have lo : (G.induce S).cliqueNum ≤ k := by
    obtain ⟨K,cp,sz⟩ := (G.induce S).exists_isNClique_cliqueNum
    have b := bound (Subtype.val '' (K : Set S)) (fun _ ⟨v,_,e⟩ => e ▸ v.property)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset,sz] at b
    apply b
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
    exact cp hx hy (fun e => ne (congrArg Subtype.val e))
  obtain ⟨c⟩ := (G.induce S).chromaticNumber_le_iff_colorable.mp (show _ ≤ (k:ℕ∞) from by
    rw [per S]; exact_mod_cast lo)
  refine ⟨fun v => if h : v ∈ S then (c ⟨v,h⟩).val else 0,?_,?_⟩
  · intro x hx; simp only [dite_eq_left hx]; exact (c _).isLt
  · intro x hx y hy adj
    simp only [dite_eq_left hx,dite_eq_left hy]
    exact fun e => c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from adj) (Fin.ext e)

theorem extension_principle : ExtensionPrinciple := by
  intro V A _ _ G s B F perf f
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite B
  rcases isEmpty_or_nonempty V with e|e
  · have no : IsEmpty A := ⟨fun i => by
      obtain ⟨x,_⟩ := s.ok i (s.top _) (s.top _) (s.bot _) (s.bot _) _ (.inl rfl)
      exact isEmptyElim x⟩
    intro S k _
    exact ⟨fun _ => 0,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  · exact perfect_of_chromatic ((Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.MainTheorem.SPGT.thm_1_2 F).mpr
      (extend_berge (f.even perf.volume.odd) (f.dual.even perf.volume.dual.odd) f.mimics f.dual.mimics))

end Lemmata.PerfectComm.Separator
