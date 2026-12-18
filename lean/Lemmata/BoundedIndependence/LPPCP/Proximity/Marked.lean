module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Link

/-! Marked six-query systems. One proof bit represents each input bit. A
positive fraction of tapes mark those addresses with equal multiplicity. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near

abbrev Tags (M k : ℕ) := Fin M × Fin k

structure Marked (M : ℕ) where
  E : Type
  X : Type
  [events : Fintype E]
  [bits : Fintype X]
  T : Test E X
  pin : Fin M → X
  k : ℕ
  pos : 0 < k
  tag : Tags M k ↪ E
  marked : ∀ i, T.query (tag i) 0 = pin i.1
  density : Fintype.card E ≤ 20 * (M*k)

attribute [instance] Marked.events Marked.bits
variable {M : ℕ} {F Y I : Type}

namespace Marked
variable (S : Marked M)

def size := Fintype.card S.E + Fintype.card S.X

def word (a : S.X → Bool) : Cube M := a ∘ S.pin

lemma many : M * S.k ≤ Fintype.card S.E := by
  simpa [Tags] using Fintype.card_le_of_injective S.tag S.tag.injective

lemma enough : M ≤ Fintype.card S.E := (Nat.le_mul_of_pos_right _ S.pos).trans S.many

lemma nonempty (hm : 0 < M) : Nonempty S.E := Fintype.card_pos_iff.mp (hm.trans_le S.enough)
end Marked

namespace Attach
open Link
variable (S : Marked M) [Fintype F] [Fintype Y] [Fintype I] [DecidableEq I]

def scale (I : Type) [Fintype I] [DecidableEq I] := Fintype.card (Tape I)

lemma scale_pos (I : Type) [Fintype I] [DecidableEq I] : 0 < scale I := Fintype.card_pos

/-- Eight parts core verifier, at most one part links and one part fresh marks.
The integer division only affects the number of marks. -/
def copies (M : ℕ) (I F : Type) [Fintype I] [DecidableEq I] [Fintype F] :=
  scale I * (Fintype.card F / M)

abbrev Events (M k : ℕ) (I F : Type) [Fintype I] [DecidableEq I] [Fintype F] :=
  (F × Fin (8 * scale I)) ⊕ (Tags M k × Tape I) ⊕ Tags M (copies M I F)

abbrev Bits (M k : ℕ) (I Y : Type) := Y ⊕ Fin M ⊕ (Tags M k × Table I)

variable (U : Test F Y) (v : S.E → View I Y Bool)

def row : Events M S.k I F → Row (Bits M S.k I Y)
  | .inl (e,_) => rewire U Sum.inl e
  | .inr (.inl (i,t)) => Link.row (v (S.tag i)) Sum.inl (.inr (.inl i.1))
      (fun f => .inr (.inr (i,f))) t
  | .inr (.inr i) => ⟨fun _ => .inr (.inl i.1),fun _ => true⟩

omit [Fintype Y] in
lemma event_count : Fintype.card (Events M S.k I F) =
    Fintype.card F * (8 * scale I) + (M*S.k * scale I + M * copies M I F) := by
  simp only [Events, Tags, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, scale]

omit [Fintype I] [DecidableEq I] in
lemma bit_count [Fintype (Table I)] : Fintype.card (Bits M S.k I Y) =
    Fintype.card Y + (M + M*S.k * Fintype.card (Table I)) := by
  simp only [Bits, Tags, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

omit [Fintype Y] in
lemma limits (hm : 0 < M) (hF : Fintype.card S.E ≤ Fintype.card F) :
    0 < copies M I F ∧ Fintype.card (Events M S.k I F) ≤ 20 * (M*copies M I F) ∧
    Fintype.card (Events M S.k I F) ≤ 10 * scale I * Fintype.card F := by
  let n := Fintype.card F
  have hn : M ≤ n := S.enough.trans hF
  have hp := Nat.div_pos hn hm
  have hlo : M * (n / M) ≤ n := Nat.mul_div_le n M
  have hhi : n ≤ 2 * (M * (n / M)) := by
    have := Nat.mod_add_div n M
    have := Nat.mod_lt n hm
    have := Nat.le_mul_of_pos_right M hp
    omega
  have hc : M * copies M I F = scale I * (M * (n / M)) := mul_left_comm ..
  have he := Nat.mul_le_mul_right (scale I) (S.many.trans hF)
  have h₁ := Nat.mul_le_mul_left (scale I) hlo
  have h₂ := Nat.mul_le_mul_left (scale I) hhi
  refine ⟨Nat.mul_pos (scale_pos I) hp,?_⟩
  rw [event_count,hc]
  change M*S.k * _ ≤ n * _ at he
  change n * _ + _ ≤ _ ∧ n * _ + _ ≤ _ * n
  constructor <;> nlinarith only [he,h₁,h₂]

variable {S} (hm : 0 < M) (hF : Fintype.card S.E ≤ Fintype.card F)

def next (hm : 0 < M) (hF : Fintype.card S.E ≤ Fintype.card F) : Marked M where
  E := Events M S.k I F
  X := Bits M S.k I Y
  T := rowTest (row S U v)
  pin i := .inr (.inl i)
  k := copies M I F
  pos := (limits (I := I) S hm hF).1
  tag := ⟨fun i => .inr (.inr i),fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
  marked _ := rfl
  density := (limits (I := I) S hm hF).2.1

lemma complete (b : Y → Bool) (z : Cube M) (hb : Good U b)
    (h : ∀ i, (v (S.tag i)).get b = z i.1) :
    ∃ a, Good (next U v hm hF).T a ∧ (next U v hm hF).word a = z := by
  let a : Bits M S.k I Y → Bool := Sum.elim b (Sum.elim z
    (fun p => p.2 (b ∘ (v (S.tag p.1)).addr)))
  refine ⟨a,?_,rfl⟩
  rintro (⟨e,j⟩|⟨i,t⟩|i)
  · exact hb e
  · exact Link.complete (Y := Bits M S.k I Y) (v (S.tag i)) Sum.inl (.inr (.inl i.1))
      (fun f => .inr (.inr (i,f))) a (fun _ => rfl) (h i).symm t
  · rfl
end Attach
end LPPCP.Near
