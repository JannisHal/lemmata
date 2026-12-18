module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Twins
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
With at most one edge changing color, a change on the inside of a
path can be moved to its right external edge by flipping the suffix.
-/
namespace Stretch
variable {V : Type} {P : Stretch V} {q : P.City → Bool}

def Steady (q : P.City → Bool) : Prop := ∀ ⦃x y : P.City⦄, P.Step x y → q x = q y

lemma Steady.eq (h : Steady q) (x : P.City) : q x = q (P.start x.1) := by
  obtain ⟨i,⟨a,ha⟩⟩ := x
  induction a with
  | zero => rfl
  | succ a ih =>
    let z : P.City := ⟨i,⟨a,by omega⟩⟩
    have hs : P.Step (⟨i,⟨a+1,ha⟩⟩ : P.City) z := ⟨rfl,.inr rfl⟩
    exact (h hs).trans (ih (by omega))

lemma unsteady (h : ¬Steady q) :
    ∃ x y : P.City, x.1 = y.1 ∧ x.2.val + 1 = y.2.val ∧ q x ≠ q y := by
  by_contra! hn
  apply h
  rintro x y ⟨he,hx|hy⟩
  · exact hn x y he hx
  · exact (hn y x he.symm hy).symm

variable [DecidableEq V] {G : SimpleGraph V} {b : Bool}

def mask (x z : P.City) : Bool := decide (x.1 = z.1 ∧ x.2.val < z.2.val)

lemma mask_jump {x y u v : P.City} (he : x.1 = y.1) (hx : x.2.val+1 = y.2.val)
    (hu : P.Step u v) (hm : mask x u ≠ mask x v) : s(x,y) = s(u,v) := by
  obtain ⟨he',hv⟩ := hu
  simp only [mask,← he'] at hm
  by_cases hh : x.1 = u.1
  · simp only [hh,true_and] at hm
    have ha : x.2.val < u.2.val ↔ ¬x.2.val < v.2.val := by
      by_cases h : x.2.val < u.2.val <;> by_cases k : x.2.val < v.2.val <;> simp_all
    rw [Sym2.eq_iff]
    rcases hv with hv|hv
    · exact .inl ⟨P.ext hh (by omega),P.ext (he.symm.trans (hh.trans he')) (by omega)⟩
    · exact .inr ⟨P.ext (hh.trans he') (by omega),P.ext (he.symm.trans hh) (by omega)⟩
  · simp [hh] at hm

lemma mask_constant {x y : P.City} (ht : Thin (P.graph G b) q)
    (he : x.1 = y.1) (hx : x.2.val+1 = y.2.val) (hn : q x ≠ q y) :
    Steady (fun z => q z ^^ mask x z) := by
  have ha : (P.graph G b).Adj x y := P.inside ⟨he,.inl hx⟩
  intro u v hu
  by_cases hh : s(x,y) = s(u,v)
  · have hm : mask x x = false := by simp [mask]
    have hm' : mask x y = true := by simp only [mask,decide_eq_true_iff]; exact ⟨he,by omega⟩
    have hh' : (q x ^^ mask x x) = (q y ^^ mask x y) := by
      cases h₁ : q x <;> cases h₂ : q y <;> simp [hm,hm',h₁,h₂] at hn ⊢
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh'
    · exact hh'.symm
  · have hc : q u = q v := by
      by_contra hv
      exact hh (ht ha hn (P.inside hu) hv)
    have hm : mask x u = mask x v := by
      by_contra hv
      exact hh (mask_jump he hx hu hv)
    simp only [hc,hm]

lemma mask_port {x : P.City} {i j : V} (h : mask x (P.port i j) = true) :
    x.1 = i ∧ j = P.r i := by
  have hh := of_decide_eq_true h
  refine ⟨hh.1,?_⟩
  by_contra hn
  have hv := hh.2
  simp [port,hn] at hv

def OuterThin (G : SimpleGraph V) (q : P.City → Bool) : Prop :=
  ∀ ⦃i j a c⦄, G.Adj i j → q (P.port i j) ≠ q (P.port j i) →
    G.Adj a c → q (P.port a c) ≠ q (P.port c a) → s(i,j) = s(a,c)

lemma Steady.complete (h : Steady q) (ht : OuterThin G q) (hg : Robust G) :
    ∀ x y, q x = q y := by
  have hh : Thin G (q ∘ P.start) := by
    intro i j k l ha hi hb hk
    refine ht ha ?_ hb ?_
    · rwa [h.eq (P.port i j),h.eq (P.port j i)]
    · rwa [h.eq (P.port k l),h.eq (P.port l k)]
  intro x y
  exact (h.eq _).trans ((hg _ hh x.1 y.1).trans (h.eq _).symm)

lemma outerThin (ht : Thin (P.graph G b) q) : OuterThin G q := by
  intro i j a c ha hi hb hj
  have hh := ht (P.exterior ha) hi (P.exterior hb) hj
  rw [Sym2.eq_iff] at hh ⊢
  exact hh.imp (fun h => ⟨congrArg Sigma.fst h.1,congrArg Sigma.fst h.2⟩)
    (fun h => ⟨congrArg Sigma.fst h.1,congrArg Sigma.fst h.2⟩)

lemma masked_outer {x y : P.City} (ht : Thin (P.graph G b) q)
    (he : x.1 = y.1) (hx : x.2.val+1 = y.2.val) (hn : q x ≠ q y) :
    OuterThin G (fun z => q z ^^ mask x z) := by
  have ha : (P.graph G b).Adj x y := P.inside ⟨he,.inl hx⟩
  have key (i j : V) (h : G.Adj i j) (hh :
      (q (P.port i j) ^^ mask x (P.port i j)) ≠ (q (P.port j i) ^^ mask x (P.port j i))) :
      s(i,j) = s(x.1,P.r x.1) := by
    have hc : q (P.port i j) = q (P.port j i) := by
      by_contra hv
      have hh' := ht ha hn (P.exterior h) hv
      rcases Sym2.eq_iff.mp hh' with ⟨hu,hv⟩|⟨hu,hv⟩
      · exact h.ne ((congrArg Sigma.fst hu).symm.trans (he.trans (congrArg Sigma.fst hv)))
      · exact h.ne.symm ((congrArg Sigma.fst hu).symm.trans (he.trans (congrArg Sigma.fst hv)))
    rw [hc] at hh
    by_cases hm : mask x (P.port i j)
    · obtain ⟨rfl,rfl⟩ := mask_port hm
      rfl
    by_cases hk : mask x (P.port j i)
    · obtain ⟨rfl,rfl⟩ := mask_port hk
      exact Sym2.eq_swap
    simp [hm,hk] at hh
  intro i j a c hi hj hu hv
  exact (key _ _ hi hj).trans (key _ _ hu hv).symm

/-- Replacing any collection of degree-two vertices by paths
    preserves the absence of bridges, with or without chords. -/
theorem robust (f : P.Fits G) (hg : Robust G) : Robust (P.graph G b) := by
  intro q h
  by_cases hs : Steady q
  · exact hs.complete (outerThin h) hg
  obtain ⟨x,y,he,hx,hn⟩ := unsteady hs
  have hc := (mask_constant h he hx hn).complete (masked_outer h he hx hn) hg
  have hgap := congrArg P.gap he
  have hy := y.2.isLt
  have hk : 0 < P.gap x.1 := by omega
  have hr : G.Adj x.1 (P.r x.1) := (f.neighbors _ hk _).mpr (.inr rfl)
  let u := P.port x.1 (P.r x.1)
  let v := P.port (P.r x.1) x.1
  have hu : mask x u = true := by
    simp [mask,u,port]
    omega
  have hv : mask x v = false := by simp [mask,v,hr.ne]
  have hq : q u ≠ q v := by
    intro e
    have hh := hc u v
    simp [hu,hv,e] at hh
  have hh := h (P.inside (x := x) (y := y) ⟨he,.inl hx⟩) hn (P.exterior hr) hq
  exfalso
  rcases Sym2.eq_iff.mp hh with ⟨_,h₂⟩|⟨h₁,_⟩
  · exact hr.ne (he.trans (congrArg Sigma.fst h₂))
  · exact hr.ne (congrArg Sigma.fst h₁)

end Stretch

end FixedHost.Rank.Graphic
