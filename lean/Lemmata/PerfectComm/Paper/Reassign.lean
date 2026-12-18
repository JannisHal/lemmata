module

public import Lemmata.PerfectComm.Paper.Sparsify
public import Lemmata.PerfectComm.Paper.Requests

@[expose] public section

/-! Preliminary lists for the sample-based merge. The choice of lists
depends only on the public data. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Merge
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm.Iterated Lemmata.PerfectComm.Multi
variable {α : Type} {G : SimpleGraph α} {V Y : Finset α} {w : α → ℝ} {p : ℝ}
  {l s : Logbook α} {e k m a t b : ℕ}

structure Preliminary (G : SimpleGraph α) (w : α → ℝ) (Y : Finset α) (l : Logbook α)
    (p : ℝ) (m : ℕ) (s : Logbook α) : Prop where
  len : ∀ f, slots f s = m
  inside : ∀ f T, (f,T) ∈ s → T ⊆ Y
  log : Logged G w p s
  lost : ∃ E, Weighted.mass w E ≤ 2*p ∧ ∀ x ∈ Y, x ∉ E → freq l x ≤ 2*freq s x+1

lemma preliminary (nn : NN w) (one : Unmixed Y l)
    (supply : ∀ f, Enough (demand f l) (color G f) w p m Y) :
    ∃ s, Preliminary G w Y l p m s := by
  obtain ⟨C,cgood,ce⟩ := supply true
  obtain ⟨D,dgood,de⟩ := supply false
  obtain ⟨L,clog,clen,cfreq⟩ := record true (C:=C) (fun i => (cgood i).2)
  obtain ⟨R,dlog,dlen,dfreq⟩ := record false (C:=D) (fun i => (dgood i).2)
  refine ⟨clip Y (L ++ R),?_,?_,?_,?_⟩
  · intro f
    rw [clip_slots,slot_append,clen,dlen]
    cases f <;> simp
  · intro f T h
    obtain ⟨⟨g,S⟩,_,eq⟩ := List.mem_map.mp h
    cases eq
    exact inter_subset_right
  · intro f T h
    obtain ⟨⟨g,S⟩,mem,eq⟩ := List.mem_map.mp h
    cases eq
    exact ((append_log clog dlog) g S mem).sub nn inter_subset_left le_rfl
  · refine ⟨shortage (demand true l) Y C ∪ shortage (demand false l) Y D,
      (nn.join ..).trans ((add_le_add ce de).trans_eq (two_mul _).symm),?_⟩
    intro x xy out
    have meetC : demand true l x ≤ count C x :=
      le_of_not_gt fun h => out (mem_union.mpr (.inl (mem_filter.mpr ⟨xy,h⟩)))
    have meetD : demand false l x ≤ count D x :=
      le_of_not_gt fun h => out (mem_union.mpr (.inr (mem_filter.mpr ⟨xy,h⟩)))
    have eq : freq (clip Y (L ++ R)) x = count C x + count D x := by
      rw [← cfreq,← dfreq,← freq_append]
      simp only [freq,clip_hits xy]
    rw [eq,freq]
    unfold demand at meetC meetD
    have sides := one x xy
    omega

def reassign (G : SimpleGraph α) (w : α → ℝ) (Y : Finset α) (l : Logbook α) (p : ℝ) (m : ℕ) :=
  if h : ∃ s, Preliminary G w Y l p m s then h.choose else []

lemma reassign_ok [Fintype α] (pg : Perfect G) (h : Ready G w V m a t e Y l)
    (hm : 1 ≤ m) (mb : m ≤ 2^b) (scale : 4*k+5*b+20 ≤ e) :
    Preliminary G w Y l (Weighted.mass w V / 2^k) m (reassign G w Y l (Weighted.mass w V / 2^k) m) := by
  have good := preliminary h.nn h.unmixed (m:=m) (p:=Weighted.mass w V / 2^k) (G:=G)
    (fun f => requests h.nn h.pos h.subset (perfect_on (perfect_color pg f) Y)
      hm mb scale (h.len f) h.log)
  rw [reassign,dite_eq_left good]
  exact good.choose_spec

end Lemmata.PerfectComm.Paper.Merge
