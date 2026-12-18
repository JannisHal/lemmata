module

public import Lemmata.BoundedIndependence.OAI.Computability.UniqueGames.PCP.PoweringLabelsLemmas
public import Lemmata.BoundedIndependence.LPPCP.PCPP

/-! Six-query verifiers and their readout maps. A `View` need not itself have
six queries. Its entire address type is constant across input sizes. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near

abbrev Test (E X : Type) := Verifier E X 6
abbrev Lab := Label 6
variable {E X I J A B : Type}

def Good (T : Test E X) (a : X → Bool) : Prop := ∀ e, T.accepts e (response T a e) = true

def err [Fintype E] (T : Test E X) (a : X → Bool) : ℝ :=
  (verifierRejectionCount T a : ℝ) / Fintype.card E

lemma err_nn [Fintype E] (T : Test E X) (a : X → Bool) : 0 ≤ err T a := by
  unfold err; positivity

lemma err_mul [Fintype E] [Nonempty E] (T : Test E X) (a : X → Bool) :
    err T a * Fintype.card E = verifierRejectionCount T a :=
  div_mul_cancel₀ _ (by positivity)

lemma good_of_lt [Fintype E] [Nonempty E] (T : Test E X) (a : X → Bool)
    (h : err T a * Fintype.card E < 1) : Good T a := by
  rw [err_mul] at h
  intro e
  by_contra! he
  have hn : (rejectedEvents T a).Nonempty := ⟨e, mem_filter.mpr ⟨mem_univ _, by simpa using he⟩⟩
  exact (not_le_of_gt h) (by exact_mod_cast card_pos.mpr hn : (1:ℝ) ≤ verifierRejectionCount T a)

structure View (I X A : Type) where
  addr : I → X
  act : (I → Bool) → A

def View.get (v : View I X A) (a : X → Bool) : A := v.act (a ∘ v.addr)

def View.map (v : View I X A) (f : A → B) : View I X B := ⟨v.addr, f ∘ v.act⟩

/-- The number of disagreements, without normalization. -/
def diff [Fintype I] [DecidableEq A] (a b : I → A) := (univ.filter fun i => a i ≠ b i).card

lemma diff_le [Fintype I] [Fintype J] [DecidableEq A] [DecidableEq B]
    {a b : I → A} {c d : J → B} (f : I → J) (hf : Function.Injective f)
    (h : ∀ i, a i ≠ b i → c (f i) ≠ d (f i)) : diff a b ≤ diff c d := by
  apply card_le_card_of_injOn f _ hf.injOn
  intro i hi; exact mem_filter.mpr ⟨mem_univ _,h i (mem_filter.mp hi).2⟩

lemma diff_tri [Fintype I] [DecidableEq A] (a b c : I → A) :
    diff a c ≤ diff a b + diff b c := by
  classical
  unfold diff
  apply le_trans _ (card_union_le _ _); apply card_le_card; intro i hi
  simp only [mem_union,mem_filter,mem_univ,true_and] at *
  exact or_iff_not_imp_left.mpr fun h => fun he => hi ((not_not.mp h).trans he)

lemma dist_diff {M : ℕ} (a b : Cube M) : dist a b = diff a b := by
  have h (i) : val (a i ^^ b i) = if a i ≠ b i then 1 else 0 := by
    cases a i <;> cases b i <;> simp [val]
  simp only [dist,h,sum_boole,diff]

lemma diff_prod [Fintype I] [Fintype J] [DecidableEq A] (a b : I → A) :
    diff (fun ij : I × J => a ij.1) (fun ij => b ij.1) = diff a b * Fintype.card J := by
  unfold diff
  rw [← card_univ, ← card_product]
  congr 1; ext; simp

/-- The interface needed from graph powering. The old first-slot bits can all be
predicted by constant-sized views. The *total* number of wrong predictions is
charged to the new error. The output is a proof-only verifier, not yet a PCPP. -/
def Boost (I : Type) (D : ℕ) (c : ℝ) : Prop :=
  ∀ {E X : Type} [Fintype E] [Nonempty E] [Fintype X] (T : Test E X),
    ∃ (F Y : Type) (_ : Fintype F) (_ : Fintype Y) (U : Test F Y) (v : E → View I Y Bool),
      Fintype.card E ≤ Fintype.card F ∧ Fintype.card F + Fintype.card Y ≤ D * Fintype.card E ∧
      (∀ a, Good T a → ∃ b, Good U b ∧ ∀ e, (v e).get b = a (T.query e 0)) ∧
      ∀ b, err U b < c → ∃ a, 2 * err T a ≤ err U b ∧
        (diff (fun e => (v e).get b) (fun e => a (T.query e 0)) : ℝ) ≤ err U b * Fintype.card E
end LPPCP.Near
