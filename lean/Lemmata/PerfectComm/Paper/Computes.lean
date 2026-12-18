module

public import Lemmata.PerfectComm.Deterministic.Tree
public import Lemmata.PerfectComm.Weighted.Batch

@[expose] public section

/-! Communication with a public result. Keeping the common set as a value
makes the final names and the second call on the reserve compositional. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted

variable {α β : Type} {G : SimpleGraph α} {U V X Y : Finset α} {a b c m n : ℕ}
  {P Q : Promise α} {F J : Finset α → Finset α → Finset α}

/-- A deterministic bit protocol with a public set-valued answer. -/
inductive Computes : Promise α → (Finset α → Finset α → Finset α) → ℕ → Prop where
  | done {P : Promise α} {F : Finset α → Finset α → Finset α} {c : ℕ} (Z : Finset α) (eq : ∀ K S, P K S → F K S = Z) : Computes P F c
  | ask {P : Promise α} {F : Finset α → Finset α → Finset α} {c a b : ℕ} {ι : Type} [Fintype ι] (who : Bool) (msg : Finset α → ι)
      (size : Fintype.card ι ≤ 2^a) (budget : a+b ≤ c)
      (children : ∀ i, Computes (fun K S => P K S ∧ msg (side who K S) = i) F b) :
      Computes P F c

namespace Computes

lemma mono (h : Computes P F a) (sub : Q ≤ P) (cost : a ≤ b)
    (eq : ∀ K S, Q K S → J K S = F K S) : Computes Q J b := by
  induction h generalizing Q b with
  | done Z out => exact .done Z fun K S hp => (eq K S hp).trans (out K S (sub K S hp))
  | ask f msg sz cap _ ih =>
    exact .ask f msg sz (cap.trans cost) fun i =>
      ih i (fun K S h => ⟨sub K S h.1,h.2⟩) le_rfl (fun K S h => eq K S h.1)

lemma pad (h : Computes P F a) (cost : a ≤ b) : Computes P F b :=
  h.mono le_rfl cost (fun _ _ _ => rfl)

lemma union (left : Computes P F a) (right : Computes P J b) :
    Computes P (fun K S => F K S ∪ J K S) (a+b) := by
  induction left with
  | @done P F c Z out =>
    suffices go : ∀ (P : Promise α) (b : ℕ), Computes P J b →
        (∀ K S, P K S → F K S = Z) → Computes P (fun K S => F K S ∪ J K S) b from
      (go _ _ right out).pad (Nat.le_add_left ..)
    clear right
    intro Q d h
    induction h with
    | done W val =>
      intro e
      exact .done (Z ∪ W) fun K S hp => by rw [e K S hp,val K S hp]
    | ask f msg sz cap _ ih =>
      intro e
      exact .ask f msg sz cap fun i => ih i fun K S h => e K S h.1
  | @ask P F c a d ι inst f msg sz cap _ ih =>
    exact .ask (b:=d+b) f msg sz (by omega) fun i =>
      ih i (right.mono (fun _ _ h => h.1) le_rfl (fun _ _ _ => rfl))

/-- The bit encoding uses only the arity bound, so all of these protocols
can also be used with the original rectangle and extension theorems. -/
lemma decide (h : Computes P F a) (spec : ∀ K S, P K S → (Disjoint K S ↔ F K S = ∅)) :
    Can P a := by
  induction h with
  | done Z eq =>
    exact (Can.leaf (Z = ∅) fun K S hp => by rw [spec K S hp,eq K S hp]).pad (Nat.zero_le _)
  | @ask P F c a b ι inst f msg sz cap _ ih =>
    let code (i : ι) : Fin (2^a) :=
      ⟨(Fintype.equivFin ι i).val,(Fintype.equivFin ι i).isLt.trans_le sz⟩
    have inj : Function.Injective code := fun i j he =>
      (Fintype.equivFin ι).injective (Fin.ext (congrArg (fun z : Fin (2^a) => z.val) he))
    apply Can.pad _ cap
    apply Can.ask f (code ∘ msg)
    intro j
    by_cases has : ∃ i, code i = j
    · obtain ⟨i,rfl⟩ := has
      exact (ih i (fun K S h => spec K S h.1)).weaken
        (fun _ _ h => ⟨h.1,inj h.2⟩) le_rfl
    · exact vacuous fun K S h => has ⟨_,h.2⟩

end Computes

def common (V K S : Finset α) := (K ∩ S) ∩ V
abbrev Locates (G : SimpleGraph α) (V : Finset α) (b : ℕ) := Computes (game G) (common V) b

lemma union_locates (left : Locates G X a) (right : Locates G Y b) :
    Locates G (X ∪ Y) (a+b) :=
  (left.union right).mono le_rfl le_rfl (fun _ _ _ => inter_union_distrib_left ..)

lemma Locates.can [Fintype α] (h : Locates G univ a) : Can (game G) a :=
  h.decide (fun _ _ _ => by simp [common,disjoint_iff_inter_eq_empty])

lemma checked_locates {t : Tree α β} {post : Finset α → β → Prop}
    (h : Checked G V a t post)
    (next : ∀ U, U ⊆ V → ∀ v, post U v → Locates G U b) : Locates G V (a+b) := by
  induction h with
  | done ok => exact (next _ le_rfl _ ok).pad (Nat.le_add_left ..)
  | @ask V post f k a d c D T pos sz cap safe _ ih =>
    have cl : (color G f).IsClique ((∅ : Finset α) : Set α) := by
      intro _ hx
      simp at hx
    let msg (I : Finset α) : Fin k :=
      if hc : (color G f).IsClique (I : Set α) then (safe I hc).choose else (safe ∅ cl).choose
    apply Computes.ask (a:=a) (b:=d+b) f msg (by simpa using sz) (by omega)
    intro i
    apply (ih i (fun U sub => next _ (sub.trans sdiff_subset))).mono
      (fun _ _ hp => hp.1) le_rfl
    rintro K S ⟨hp,eq⟩
    have ok : (color G f).IsClique (side f K S : Set α) :=
      fun _ hx _ hy ne => side_clique hp f hx hy ne
    have avoid : Disjoint (side f K S) (D i) := by
      rw [← eq,show msg (side f K S) = (safe _ ok).choose from dite_eq_left ok]
      exact (safe _ ok).choose_spec
    ext x
    simp only [common,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2,disjoint_left.mp avoid (common_side h.1.1 h.1.2 f)⟩,
      fun h => ⟨h.1,h.2.1⟩⟩

end Lemmata.PerfectComm.Paper
