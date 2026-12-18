module

public import Lemmata.PerfectComm.Paper.Computes
public import Lemmata.PerfectComm.Deterministic.Stage

@[expose] public section

/-! Stages with reserves. A deletion tree's candidate set Z includes the reserve R.
Its active set is Z \ R. The logbook records both lists, tagged by their owner,
and retains repeated occurrences. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical
open StabGen (Tree Checked)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots slot_total)

variable {α β γ : Type} {G : SimpleGraph α} {U V X R Z : Finset α} {w : α → ℝ}
  {m a t e r b c d : ℕ} {l : Logbook α}

abbrev Report (α : Type) := Finset α × Logbook α
abbrev Routine (α : Type) := Finset α → (α → ℝ) → Tree α (Report α)

/-- Postcondition at every leaf of a stage, also at leaves that no inputs reach. -/
structure Valid (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (m a t e r : ℕ) (Z : Finset α) (ρ : Report α) : Prop where
  subset : Z ⊆ V
  held : ρ.1 ⊆ Z
  size : ρ.1.card ≤ r
  listed : ∀ f T, (f,T) ∈ ρ.2 → T ⊆ Z \ ρ.1
  active : StabGen.Stage G w V m a t e (Z \ ρ.1) ρ.2
  zero : Weighted.mass w V = 0 → Z = V ∧ ρ = (∅,[])

/-- Definition stage. Checked supplies the message budget and preservation of common
vertices through the owner's choice of a disjoint deletion at each node. -/
def Stage (G : SimpleGraph α) (m a t e r b : ℕ) (run : Routine α) :=
  ∀ V w, NN w → Checked G V b (run V w) (Valid G w V m a t e r)

lemma Valid.empty (zero : Weighted.mass w V = 0) : Valid G w V m a t e r V (∅,[]) := by
  refine ⟨le_rfl,empty_subset _,by simp,by simp,⟨by simp [slots],by simp [Logged],?_⟩,
    fun _ => ⟨rfl,rfl⟩⟩
  have eq : damp w a [] = w := by ext; simp [damp,freq,hits]
  simp [eq,zero]

/-- Restrict both lists to the final active candidates. -/
def clip (U : Finset α) (l : Logbook α) : Logbook α :=
  l.map fun i => (i.1,i.2 ∩ U)

@[simp] lemma clip_slots (f : Bool) (U : Finset α) (l : Logbook α) :
    slots f (clip U l) = slots f l := by
  induction l with
  | nil => rfl
  | cons i l ih => cases i; simp [slots,clip] at ih ⊢; exact ih

lemma clip_hits {x : α} (hx : x ∈ U) (f : Bool) (l : Logbook α) :
    hits f x (clip U l) = hits f x l := by
  induction l with
  | nil => rfl
  | cons i l ih => cases i; simp [hits,clip,hx] at ih ⊢; exact ih

lemma clip_damp (w : α → ℝ) (a : ℕ) (l : Logbook α) (U : Finset α) :
    Weighted.mass (damp w a (clip U l)) U = Weighted.mass (damp w a l) U := by
  apply sum_congr rfl
  intro x hx
  simp only [damp,freq,clip_hits hx]

lemma Valid.make (pw : 0 < Weighted.mass w V) (nn : NN w) (sub : Z ⊆ V) (held : R ⊆ Z) (size : R.card ≤ r)
    (ok : StabGen.Stage G w V m a t e (Z \ R) l) :
    Valid G w V m a t e r Z (R,clip (Z \ R) l) := by
  refine ⟨sub,held,size,?_,⟨fun f => (clip_slots ..).le.trans (ok.len f),?_,?_⟩,
    fun zero => (pw.ne' zero).elim⟩
  · intro f T h
    obtain ⟨⟨g,S⟩,_,eq⟩ := List.mem_map.mp h
    cases eq
    exact inter_subset_right
  · intro f T h
    obtain ⟨⟨g,S⟩,mem,eq⟩ := List.mem_map.mp h
    cases eq
    exact (ok.log g S mem).sub nn inter_subset_left le_rfl
  · exact (clip_damp ..).le.trans ok.total

/-- Run a subtree on the active candidates. Protected vertices are kept in every
branch and become available again when the subtree returns. -/
def protect (R : Finset α) : Tree α β → (Finset α → β → Tree α γ) → Tree α γ
  | .done U x,F => F U x
  | .ask f k D T,F => .ask f k (fun i => D i \ R) (fun i => protect R (T i) F)

lemma protect_ok {T : Tree α β} {P : Finset α → β → Prop} {Q : Finset α → γ → Prop}
    {F : Finset α → β → Tree α γ} (h : Checked G V b T P)
    (cost : b+c ≤ d)
    (next : ∀ U, U ⊆ V → ∀ x, P U x → Checked G (U ∪ R) c (F U x) Q) :
    Checked G (V ∪ R) d (protect R T F) Q := by
  induction h generalizing d with
  | done ok => exact (next _ le_rfl _ ok).pad (by omega)
  | @ask V P f k a n m D T pos sz cap safe _ ih =>
    rw [protect]
    refine .ask pos sz (b:=n+c) (by omega) ?_ ?_
    · intro K cl
      obtain ⟨i,dis⟩ := safe K cl
      exact ⟨i,dis.mono_right sdiff_subset⟩
    · intro i
      rw [show (V ∪ R) \ (D i \ R) = (V \ D i) ∪ R by ext; simp; tauto]
      exact ih i le_rfl (fun U sub => next _ (sub.trans sdiff_subset))

end Lemmata.PerfectComm.Paper
