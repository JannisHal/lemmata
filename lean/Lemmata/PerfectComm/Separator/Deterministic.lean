module

public import Lemmata.PerfectComm.Separator.Bounds

/-! Simultaneous success of the two sampling steps is impossible. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator.Fast
open Classical
variable {V A : Type} {G : SimpleGraph V} [Finite V] [Finite A]

def others (q : A → Input G) (i : A) := (fun j => label (q j)) '' ({i}ᶜ : Set A)

def fail (q : A → Input G) :=
  {i | ∃ C ∈ early G (tests G (others q i)), Sep (q i) C}

lemma deterministic (ext : ExtensionPrinciple) (perf : Perfect G)
    (hn : 2^20 ≤ Nat.card V) (size : Nat.card A = (Nat.card V)^4)
    (q : A → Input G) (many : 3*(fail q).ncard ≤ Nat.card A)
    (loss : SparseLoss q (fun i => label (q i)) (budget (Nat.card V)))
    (dual : SparseLoss (fun i => (q i).dual) (fun i => (label (q i))ᶜ) (budget (Nat.card V))) :
    False := by
  let D := (fail q)ᶜ
  have good (i : D) : Realizes (q i) (tests G (others q i)) :=
    realizes (fun c hc sep => i.property ⟨c,hc,sep⟩)
  have incl (i j : D) (ne : i ≠ j) : label (q j) ∈ others q i :=
    ⟨j,fun e => ne (Subtype.ext (Eq.symm e)),rfl⟩
  have five := perf.volume.odd.five
  obtain ⟨s,sq,sl⟩ := survey_of_ok five _ _ good incl
  obtain ⟨B,hb,sym⟩ := s.symmetricSet five
  obtain ⟨F,f⟩ := fits_exists sym
  have pf := ext perf f
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite B
  have l : SparseLoss s.q s.L (budget (Nat.card V)) := by rw [sq,sl]; exact loss.restrict D
  have d : SparseLoss s.dual.q s.dual.L (budget (Nat.card V)) := by
    change SparseLoss (fun i => (s.q i).dual) (fun i => (s.L i)ᶜ) _
    rw [sq,sl]; exact dual.restrict D
  have prod := f.volume pf (fun _ => hom_size f perf.volume pf.volume l)
    (fun _ => hom_size f.dual perf.volume.dual pf.volume.dual d)
  have small := product_lt hn (edge_sum G)
  have cover := Set.ncard_union_le (fail q) D
  rw [Nat.card_coe_set_eq] at hb
  rw [show fail q ∪ D = Set.univ from Set.union_compl_self _,Set.ncard_univ] at cover
  omega

end Lemmata.PerfectComm.Separator.Fast
