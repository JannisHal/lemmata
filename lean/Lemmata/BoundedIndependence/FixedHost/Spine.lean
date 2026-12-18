module

public import Lemmata.BoundedIndependence.FixedHost.Translate
public import Lemmata.BoundedIndependence.FixedHost.Walk
public import Mathlib.Tactic.DeriveFintype
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A successor permutation goes from a distinguished point through the
    entries of a nonrepeating list, back to that point. -/
namespace FixedHost
open Finset
variable {I : Type}

def Follows (σ : Equiv.Perm (Option I)) (a : Option I) : List I → Prop
  | [] => σ a = none
  | i :: l => σ a = some i ∧ Follows σ (some i) l

namespace Follows
variable {σ : Equiv.Perm (Option I)} {a : Option I} {l : List I}

lemma outside (h : Follows σ a l) (ha : match a with
    | none => True | some i => i ∉ l) (hn : l.Nodup) {i : I} (hi : i ∈ l) :
    σ (some i) ≠ some i := by
  induction l generalizing a with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hl,ht⟩ := h
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl|hi
    · intro he
      have hh := σ.injective (hl.trans he.symm)
      subst a
      exact ha List.mem_cons_self
    · exact ih ht hj hn' hi

lemma change {τ : Equiv.Perm (Option I)} (h : Follows σ a l)
    (ha : τ a = σ a) (hh : ∀ i ∈ l, τ (some i) = σ (some i)) :
    Follows τ a l := by
  induction l generalizing a with
  | nil => exact ha.trans h
  | cons j l ih =>
    obtain ⟨hl,ht⟩ := h
    exact ⟨ha.trans hl,ih ht (hh j List.mem_cons_self) fun i hi => hh i (List.mem_cons_of_mem _ hi)⟩

lemma exists_perm [DecidableEq I] (hn : l.Nodup) :
    ∃ σ : Equiv.Perm (Option I), Follows σ none l ∧
       ∀ i ∉ l, σ (some i) = some i := by
  induction l with
  | nil => exact ⟨Equiv.refl _,rfl,fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨σ,hσ,hfix⟩ := ih hl
    let τ := (Equiv.swap none (some i)).trans σ
    have hkeep : ∀ j, j ≠ i → τ (some j) = σ (some j) := by
      intro j hj
      simp only [τ,Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa)]
    refine ⟨τ,⟨by simp [τ,hfix i hi],?_⟩,?_⟩
    · have hstart : τ (some i) = σ none := by simp [τ]
      have hsame : ∀ j ∈ l, τ (some j) = σ (some j) := by
        intro j hj
        exact hkeep j (by rintro rfl; contradiction)
      cases l with
      | nil => exact hstart.trans hσ
      | cons j l =>
        obtain ⟨h0,h1⟩ := hσ
        exact ⟨hstart.trans h0, h1.change (hsame j List.mem_cons_self)
          (fun k hk => hsame k (List.mem_cons_of_mem _ hk))⟩
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      exact (hkeep j hj.1).trans (hfix j hj.2)

end Follows

structure Spine (l : List I) where
  next : Equiv.Perm (Option I)
  follows : Follows next none l
  unique : l.Nodup

namespace Spine
variable {l : List I}

noncomputable def ofList [DecidableEq I] (hn : l.Nodup) : Spine l :=
  ⟨_,(Follows.exists_perm hn).choose_spec.1,hn⟩

lemma after_ne (s : Spine l) {i} (hi : i ∈ l) :
    s.next (some i) ≠ some i := s.follows.outside trivial s.unique hi

lemma before_ne (s : Spine l) {i} (hi : i ∈ l) :
    s.next.symm (some i) ≠ some i := by
  intro he
  exact s.after_ne hi ((congrArg s.next he).symm.trans (s.next.apply_symm_apply _))

end Spine

inductive City {V J : Type} (rows : J → Finset V) (p : ℕ) where
  | u : J → City rows p
  | out : J → City rows p
  | site : (j : J) → ↥(rows j) → Fin 8 → City rows p
  | guard : Option J → City rows p
  | gate : Option V → City rows p
  | pad : Fin p → City rows p
deriving DecidableEq, Fintype

variable {V J : Type} [Fintype V] [Fintype J]

theorem City.size (rows : J → Finset V) (p : ℕ) (ht : ∀ j, (rows j).card = 3) :
    Fintype.card (City rows p) = 27*Fintype.card J + Fintype.card V + 2 + p := by
  rw [← Fintype.card_congr (City.proxyTypeEquiv rows p)]
  simp [Fintype.card_sum,Fintype.card_sigma,Fintype.card_option,ht]
  omega

end FixedHost
