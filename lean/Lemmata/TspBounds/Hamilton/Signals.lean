module

public import Lemmata.TspBounds.Hamilton.Clean

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Read a cyclic wire trace from any nonempty union of clean components. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount TspCount.Road Row
open FixedHost.Rank (Cube)
variable {I V : Type} [DecidableEq V] (P : Network I V) (u : Cube V) (s : Tie I → Strip)

def before := P.road (P.yes u) (Equiv.refl _) s
def baseCity (p : Port I) : Core I := (p.1,if p.2 = 2 then 6 else 1)

open scoped Classical in
def signal (f : City s → Prop) (p : Port I) :=
  P.incoming u p && decide (f (.inl (baseCity p)))

open scoped Classical in
def turnsAt [Fintype I] (f : City s → Prop) :=
  univ.filter (fun i => f (.inl (i,1)))

variable {P u s} {f : City s → Prop}

lemma fragment (hf : (P.before u s).Stable (P.factor u s) f) (i : I) :
    (∀ c o, external (P.pattern (P.yes u) (P.incoming u) i) (side c o) = true →
      (f (.inl (i,side c o)) ↔ f (.inl (baseCity (i,c))))) ∧
    ∀ k, f (.inl (i,k)) → f (.inl (i,1)) ∨
      (P.incoming u (i,2) = true ∧ f (.inl (i,6))) := by
  obtain ⟨hg,ht,_⟩ := Bundle.reduce _ _ _ hf
  obtain ⟨x,y,z,he,hm⟩ := P.clean_at u i
  have ha (a) (h : rail (selected x y z) a = true) :
      f (.inl (i,Row.start a)) ↔ f (.inl (i,Row.start a + 1)) := by
    refine hg (.inl (i,a)) ?_
    change 0 < (rail (P.seed u i) a).toNat
    rw [P.seed_eq u hm,h]
    decide
  have hb (a) : f (.inl (i,left a)) ↔ f (.inl (i,right a)) := by
    have hh := ht (i,a) Nat.zero_lt_one
    simpa [ties,shift] using hh
  have hz : P.incoming u (i,2) = z := by
    have h := P.external_at (P.yes u) (P.incoming u) (i,2) false
    change external (P.pattern (P.yes u) (P.incoming u) i)
      (side 2 (bit (P.flips (P.yes u) i) 2 ^^ false)) = P.incoming u (i,2) at h
    rw [hm] at h
    generalize bit (P.flips (P.yes u) i) 2 = r at h
    cases r <;> exact h.symm
  rw [hm,hz]
  exact Row.cut x y z (fun k => f (.inl (i,k))) he ha hb

lemma pass (hf : (P.before u s).Stable (P.factor u s) f) (p : Port I)
    (hp : P.incoming u (P.next p) = true) :
    f (.inl (baseCity (P.next p))) ↔ f (.inl (baseCity p)) := by
  have h₁ := (fragment hf (P.next p).1).1 (P.next p).2
    (bit (P.flips (P.yes u) (P.next p).1) (P.next p).2 ^^ false)
    ((P.external_at _ _ (P.next p) false).trans hp)
  have h₂ := (fragment hf p.1).1 p.2 (bit (P.flips (P.yes u) p.1) p.2 ^^ true)
    ((P.external_at _ _ p true).trans hp)
  have hw : f (.inl (P.contact (P.yes u) (P.next p) false)) ↔
      f (.inl (P.contact (P.yes u) (P.next.symm (P.next p)) true)) := by
    refine hf (.inl (.inr (P.next p))) ?_
    change 0 < (P.incoming u (P.next p)).toNat
    rw [hp]; decide
  rw [P.next.symm_apply_apply] at hw
  exact h₁.symm.trans (hw.trans h₂)

lemma signals (hf : (P.before u s).Stable (P.factor u s) f) (p : Port I) :
    P.signal u s f (P.next p) = true ↔
      P.incoming u (P.next p) = true ∧ f (.inl (baseCity p)) := by
  classical
  by_cases hp : P.incoming u (P.next p) = true
  · simp [signal,hp,pass hf p hp]
  · simp [signal,hp]

lemma trace [Fintype I] (hf : (P.before u s).Stable (P.factor u s) f) (hne : ∃ v, f v) :
    P.Trace (turnsAt s f) (P.signal u s f) := by
  classical
  have hstep (p : Port I) : P.signal u s f (P.next p) = true ↔
      (P.incoming u p ^^ decide (p.2 ≠ 2)) = true ∧ f (.inl (baseCity p)) := by
    rw [signals hf,P.advance]
  constructor
  · have hh : ∃ i k, f (.inl (i,k)) := by
      obtain ⟨v,hv⟩ := hne
      rcases v with ⟨i,k⟩|⟨a,x⟩
      · exact ⟨i,k,hv⟩
      · obtain ⟨_,_,hi⟩ := Bundle.reduce _ _ _ hf
        exact ⟨_,_,(hi a x).mp hv⟩
    obtain ⟨i,k,hk⟩ := hh
    rcases (fragment hf i).2 k hk with h|⟨hz,h⟩
    · by_cases hi : P.incoming u (i,0) = true
      · exact ⟨(i,0),by simp [signal,hi,baseCity,h]⟩
      · exact ⟨P.next (i,0),(hstep _).mpr (by simp [hi,baseCity,h])⟩
    · exact ⟨(i,2),by simp [signal,hz,baseCity,h]⟩
  · intro p
    have h := hstep p
    by_cases hz : p.2 = 2
    · have he : P.signal u s f (P.next p) = P.signal u s f p :=
        Bool.eq_iff_iff.mpr (by rw [h]; simp [hz,signal])
      simp [he,hz]
    · have he : P.signal u s f (P.next p) =
          (!(P.incoming u p) && decide (f (.inl (p.1,1)))) :=
        Bool.eq_iff_iff.mpr (by rw [h]; simp [hz,baseCity])
      rw [he]
      cases ha : P.incoming u p <;> simp [signal,ha,hz,turnsAt,baseCity]
  · intro p hp h
    rw [Bool.eq_false_iff]
    intro hn
    simp [signal] at h
    have := (hstep p).mp hn
    simp [hp,h.1] at this

end Hamilton.Network
