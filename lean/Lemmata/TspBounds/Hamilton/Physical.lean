module

public import Lemmata.TspBounds.Common.Relabel
public import Lemmata.TspBounds.Hamilton.Bridges

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! All metrics live on the same labels. In physical coordinates the
wires are fixed. Only the two attachments at contacts 3 and 5 move. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)

def exchange (b : Bool) (k : Fin 12) : Fin 12 :=
  if b then (if k = 3 then 5 else if k = 5 then 3 else k) else k

lemma invol (b : Bool) (k : Fin 12) : exchange b (exchange b k) = k := by
  revert b k; decide +kernel

variable {I V : Type} (b : Cube I) (s : Tie I → Strip)

def relabel : Equiv.Perm (Core I) where
  toFun p := (p.1,exchange (b p.1) p.2)
  invFun p := (p.1,exchange (b p.1) p.2)
  left_inv _ := Prod.ext rfl (invol _ _)
  right_inv _ := Prod.ext rfl (invol _ _)

def rename : Equiv.Perm (City s) := Equiv.sumCongr (relabel b) (Equiv.refl _)

def loose (a : Fin 6) := a = 3 ∨ a = 4
instance (a) : Decidable (loose a) := by unfold loose; infer_instance

lemma loose_left (a : Fin 6) : loose a ↔ left a = 3 ∨ left a = 5 := by
  revert a; decide +kernel

lemma right_fixed (z : Bool) (a : Fin 6) : exchange z (right a) = right a := by
  revert z a; decide +kernel

lemma left_fixed (z : Bool) (a : Fin 6) (h : ¬ loose a) : exchange z (left a) = left a := by
  revert z a h; decide +kernel

lemma comparable (x y : Bool) (a : Fin 9) :
    ∃ d : Fin 9,
      (exchange x (start d) = exchange y (start a) ∧
        exchange x (start d + 1) = exchange y (start a + 1)) ∨
      (exchange x (start d) = exchange y (start a + 1) ∧
        exchange x (start d + 1) = exchange y (start a)) := by
  revert x y a; decide +kernel

lemma same_plug (a s x y o : Bool) (c : Fin 3) :
    exchange x (side c (bit (orient a s x) c ^^ o)) =
      exchange y (side c (bit (orient a s y) c ^^ o)) := by
  revert a s x y o c; decide +kernel

namespace Network
variable (P : Network I V) (b c : Cube I) (σ : Equiv.Perm I) (s : Tie I → Strip)

def physical := (P.road b σ s).change (rename b s)
def graph := (P.physical b σ s).graph
def host : SimpleGraph (City s) where
  Adj x y := ∃ b, (P.graph b σ s).Adj x y
  symm := ⟨by rintro x y ⟨b,hb⟩; exact ⟨b,hb.symm⟩⟩
  loopless := ⟨by rintro _ ⟨b,h⟩; exact h.ne rfl⟩

lemma sub : P.graph b σ s ≤ P.host σ s := fun _ _ h => ⟨b,h⟩

lemma physical_simple : (P.physical b σ s).Simple :=
  (P.road_simple b σ s).change (rename b s).injective

lemma edge (e : Route s) :
    (P.graph b σ s).Adj ((P.physical b σ s).src e) ((P.physical b σ s).dst e) :=
  Road.adj _ _ ((P.physical_simple b σ s).ne _)

lemma contacts_equal (p : Port I) (o : Bool) :
    relabel b (P.contact b p o) = relabel c (P.contact c p o) :=
  Prod.ext rfl (same_plug _ _ _ _ _ _)

lemma entry_formula (i : I) (a : Fin 6) (ha : loose a) :
    (P.physical b σ s).src (Bundle.entry (i,a)) =
      .inl (i,exchange (b i) (left a)) := by
  rcases ha with rfl|rfl <;> rfl

lemma entry_fixed (i : I) (a : Fin 6) (ha : ¬ loose a) :
    (P.physical b σ s).src (Bundle.entry (i,a)) =
      (P.physical c σ s).src (Bundle.entry (i,a)) := by
  let j := if a = 1 then σ.symm i else i
  change Sum.inl (j,exchange (b j) (left a)) = Sum.inl (j,exchange (c j) (left a))
  rw [left_fixed _ _ ha,left_fixed _ _ ha]

def movedAt (b c : Cube I) (s : Tie I → Strip) (e : Route s) :=
  ∃ i a, loose a ∧ b i ≠ c i ∧ e = Bundle.entry (i,a)

lemma unchanged (e : Route s) (h : ¬ movedAt b c s e) :
    (P.graph b σ s).Adj ((P.physical c σ s).src e) ((P.physical c σ s).dst e) := by
  refine ⟨(P.physical_simple c σ s).ne e,?_⟩
  rcases e with (⟨i,a⟩|p)|((⟨i,a⟩|⟨i,a⟩)|e)
  · obtain ⟨d,hd⟩ := comparable (b i) (c i) a
    refine ⟨.inl (.inl (i,d)),?_⟩
    rcases hd with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inl ⟨congrArg (fun k => Sum.inl (i,k)) h₁,congrArg (fun k => Sum.inl (i,k)) h₂⟩
    · exact .inr ⟨congrArg (fun k => Sum.inl (i,k)) h₁,congrArg (fun k => Sum.inl (i,k)) h₂⟩
  · exact ⟨.inl (.inr p),.inl ⟨congrArg Sum.inl (P.contacts_equal b c _ _),
      congrArg Sum.inl (P.contacts_equal b c _ _)⟩⟩
  · refine ⟨Bundle.entry (i,a),.inl ⟨?_,rfl⟩⟩
    by_cases ha : loose a
    · have he : b i = c i := by_contra fun hn => h ⟨i,a,ha,hn,rfl⟩
      change _ = (P.physical c σ s).src (Bundle.entry (i,a))
      rw [P.entry_formula b _ _ _ _ ha,P.entry_formula c _ _ _ _ ha,he]
    · exact P.entry_fixed b c σ s i a ha
  · refine ⟨Bundle.exit (i,a),.inl ⟨?_,rfl⟩⟩
    change Sum.inl (i,exchange (b i) (right a)) = Sum.inl (i,exchange (c i) (right a))
    rw [right_fixed,right_fixed]
  · exact ⟨.inr (.inr e),.inl ⟨rfl,rfl⟩⟩

variable [Fintype I] [DecidableEq I]

lemma degrees_physical (x : City s) : valency (P.graph b σ s) x ≤ 3 ∧
    ((∀ a, (s a).chords ≠ 0) → valency (P.graph b σ s) x = 3) := by
  obtain ⟨v,rfl⟩ := (rename b s).surjective x
  rw [graph,(P.physical_simple b σ s).degree,physical,deg_change]
  exact P.degrees b σ s v

variable [DecidableEq V] [Nonempty I] {u : Cube V} {J : Finset I}
variable {P s}

lemma robust (h : (P.before u s).Marks (P.factor u s) (tip s) J) (b : Cube I) :
    Robust (P.graph b (spliceAt J) s) :=
  (P.physical_simple b (spliceAt J) s).robust (resilient h b).change

end Network
end Hamilton
