module

public import Lemmata.BoundedIndependence.FixedHost.RowGraph
public import Mathlib.Tactic.FinCases
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! No row cut is assumed. The proof uses the no-closed-component
    consequence of the ordinary subtour inequalities. -/
namespace FixedHost
open Finset
variable {X V : Type} [Fintype X] [DecidableEq X]

theorem Wired.stays {G : SubtourFree X} {t : Tile X} (H : Wired G t)
    (P : X → Prop) (hi : ∀ k, P (t.pt k)) (hp : H.readout.p = 0)
    (hq : H.readout.q = 0)
    (hc : ∀ x ∈ t.cs, 0 < G.w (t.pt 2) x → P x)
    (hd : ∀ x ∈ t.ds, 0 < G.w (t.pt 5) x → P x)
    (k : Fin 8) (x : X) (hx : 0 < G.w (t.pt k) x) : P x := by
  change G.w (t.pt 0) t.before = 0 at hp
  change G.w (t.pt 7) t.after = 0 at hq
  fin_cases k
  · rcases H.at0 x hx with rfl|rfl|rfl
    · exact hi _
    · exact hi _
    · exact False.elim (Nat.ne_of_gt hx hp)
  · rcases H.at1 x hx with rfl|rfl <;> exact hi _
  · rcases H.at2 x hx with rfl|rfl|h
    · exact hi _
    · exact hi _
    · exact hc _ h hx
  · rcases H.at3 x hx with rfl|rfl|rfl <;> exact hi _
  · rcases H.at4 x hx with rfl|rfl|rfl <;> exact hi _
  · rcases H.at5 x hx with rfl|rfl|h
    · exact hi _
    · exact hi _
    · exact hd _ h hx
  · rcases H.at6 x hx with rfl|rfl <;> exact hi _
  · rcases H.at7 x hx with rfl|rfl|rfl
    · exact hi _
    · exact hi _
    · exact False.elim (Nat.ne_of_gt hx hq)

namespace RowGraph
variable {vs : Finset V} {G : SubtourFree X} {S : RowShape X V vs} {b : Bool}
    (H : RowGraph G S b)

def zone (H : RowGraph G S b) (x : X) :=
  (x = S.u ∧ H.frame.outU = 0) ∨ (x = S.v ∧ H.frame.outV = 0) ∨
    ∃ i ∈ vs, (H.wires i).readout.p = 0 ∧ ∃ k, x = (S.t i).pt k

def clean (H : RowGraph G S b) :=
  H.frame.deficit = 0 ∧ ∀ i ∈ vs, (H.wires i).readout.deficit = 0

def noSingle (H : RowGraph G S b) := H.frame.outU ≠ 1 ∧ H.frame.outV ≠ 1

lemma toC (hc : H.clean) {x y : X} (hx : x = S.u ∨ x = S.v ∨ x ∈ S.cs)
    (hy : y ∈ S.cs) (he : 0 < G.w x y) : H.zone y := by
  rw [← S.contactsC] at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hd : 0 < (H.wires i).readout.c := by
    refine G.count_nonzero (y := x) ?_ ((G.symm x _).symm ▸ he)
    rw [S.portC i hi]
    simpa only [mem_insert] using hx
  have hm := (H.wires i).readout.clean (hc.2 i hi)
  exact Or.inr (Or.inr ⟨i,hi,by omega,2,rfl⟩)

lemma toD (hc : H.clean) {x y : X} (hx : x = S.u ∨ x ∈ S.ds)
    (hy : y ∈ S.ds) (he : 0 < G.w x y) : H.zone y := by
  rw [← S.contactsD] at hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hd : 0 < (H.wires i).readout.d := by
    refine G.count_nonzero (y := x) ?_ ((G.symm x _).symm ▸ he)
    rw [S.portD i hi]
    simpa only [mem_insert] using hx
  have hm := (H.wires i).readout.clean (hc.2 i hi)
  exact Or.inr (Or.inr ⟨i,hi,by omega,5,rfl⟩)

lemma includeU (hn : H.noSingle) (h : 0 < H.frame.uv+H.frame.uc+H.frame.ud) :
    H.zone S.u := by
  have := H.frame.degU
  have := hn.1
  exact Or.inl ⟨rfl,by omega⟩

lemma includeV (hn : H.noSingle) (h : 0 < H.frame.uv+H.frame.vc) :
    H.zone S.v := by
  have := H.frame.degV
  have := hn.2
  exact Or.inr (Or.inl ⟨rfl,by omega⟩)

lemma closed (hc : H.clean) (hn : H.noSingle) (x : X) (hx : H.zone x)
    (y : X) (hy : 0 < G.w x y) : H.zone y := by
  rcases hx with ⟨rfl,ho⟩|⟨rfl,ho⟩|⟨i,hi,hp,k,rfl⟩
  · rcases H.onU _ hy with hout|rfl|hC|hD
    · exact False.elim ((Nat.ne_of_gt (G.count_nonzero hout hy)) ho)
    · apply H.includeV hn
      change 0 < H.frame.uv at hy
      omega
    · exact H.toC hc (Or.inl rfl) hC hy
    · exact H.toD hc (Or.inl rfl) hD hy
  · rcases H.onV _ hy with hout|rfl|hC
    · exact False.elim ((Nat.ne_of_gt (G.count_nonzero hout hy)) ho)
    · apply H.includeU hn
      rw [G.symm] at hy
      change 0 < H.frame.uv at hy
      omega
    · exact H.toC hc (Or.inr (Or.inl rfl)) hC hy
  · have hm := (H.wires i).readout.clean (hc.2 i hi)
    have hq : (H.wires i).readout.q = 0 := by omega
    refine (H.wires i).stays H.zone (fun a =>
      Or.inr (Or.inr ⟨i, hi, hp, a, rfl⟩)) hp hq ?_ ?_ k y hy
    · intro z hz hpos
      have hmC : (S.t i).pt 2 ∈ S.cs := by
        rw [← S.contactsC]
        exact mem_image_of_mem _ hi
      rw [S.portC i hi, mem_insert, mem_insert] at hz
      rcases hz with rfl|rfl|hz
      · rw [G.symm] at hpos
        have huc : 0 < H.frame.uc := G.count_nonzero hmC hpos
        exact H.includeU hn (by omega)
      · rw [G.symm] at hpos
        have hvc : 0 < H.frame.vc := G.count_nonzero hmC hpos
        exact H.includeV hn (by omega)
      · exact H.toC hc (Or.inr (Or.inr hmC)) hz hpos
    · intro z hz hpos
      have hmD : (S.t i).pt 5 ∈ S.ds := by
        rw [← S.contactsD]
        exact mem_image_of_mem _ hi
      rw [S.portD i hi, mem_insert] at hz
      rcases hz with rfl|hz
      · rw [G.symm] at hpos
        have hud : 0 < H.frame.ud := G.count_nonzero hmD hpos
        exact H.includeU hn (by omega)
      · exact H.toD hc (Or.inr hmD) hz hpos

lemma one_anchor (hc : H.clean) : H.frame.outU = 1 ∨ H.frame.outV = 1 := by
  by_contra! h
  have hn : H.noSingle := h
  have hs : ∃ x, H.zone x := by
    have := H.frame.cap
    by_cases hu : H.frame.outU = 0
    · exact ⟨S.u,Or.inl ⟨rfl,hu⟩⟩
    · exact ⟨S.v,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩
  have he : ¬ H.zone S.spare := by
    rintro (⟨h,_⟩|⟨h,_⟩|⟨i,hi,_,k,h⟩)
    · exact S.extra.1 h
    · exact S.extra.2.1 h
    · exact S.extra.2.2 i hi k h
  refine G.no_closed H.zone hs ⟨S.spare,he⟩ ?_ (H.closed hc hn)
  have hh := hc.1
  rw [H.anchor_deficit] at hh
  intro x hx
  rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩|⟨i,hi,_,k,rfl⟩
  · have := G.loss_add S.u
    omega
  · have := G.loss_add S.v
    omega
  · exact (H.wires i).full (hc.2 i hi) k

/-- All the local conditions for the parity computation come from
    the tour and the specified neighborhoods of the metric. -/
theorem realizes (H : RowGraph G S b) :
    Realizes vs b (fun i => (H.wires i).readout) H.frame where
  sideC := H.countC
  sideD := H.countD
  evenPrice := H.evenPrice
  oddPrice := H.oddPrice
  cuts := by
    intro ha hs
    have hn := H.one_anchor ⟨ha,hs⟩
    have hc := H.countC
    have hd := H.countD
    have hsame : (∑ i ∈ vs, (H.wires i).readout.c) =
        ∑ i ∈ vs, (H.wires i).readout.d := by
      refine sum_congr rfl ?_
      intro i hi
      have := (H.wires i).readout.clean (hs i hi)
      omega
    have := H.frame.degU
    have := H.frame.degV
    unfold RowFrame.deficit at ha
    omega

end RowGraph
end FixedHost
