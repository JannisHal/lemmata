module

public import Lemmata.BoundedIndependence.CSP.Rank
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Clauses and the conflict graph on the scopes of a fixed system of equations.
A pattern is an equation together with a value for each of its variables. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace CSP
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- An equation and a value for each of its variables. As a clause it excludes exactly this
local assignment. As a vertex of the conflict graph it proposes it. -/
abbrev Pattern (S : I → Finset V) := Σ i : I, (S i → Bool)

/-- The values of `y` on the scope of equation `i`. -/
def restrict (S : I → Finset V) (y : Cube V) (i : I) : S i → Bool := fun v => y v.1

/-- Extension by `false` outside the scope. -/
def extend {U : Finset V} (s : U → Bool) : Cube V := fun v => if h : v ∈ U then s ⟨v,h⟩ else false

omit [Fintype I] [Fintype V] [DecidableEq I] in
lemma parity_restrict (S : I → Finset V) (y : Cube V) (i : I) :
    parity (S i) (extend (restrict S y i)) = parity (S i) y := by
  have h : ∑ v ∈ S i, (extend (restrict S y i) v).toNat = ∑ v ∈ S i, (y v).toNat :=
    sum_congr rfl fun v hv => by simp [extend, restrict, hv]
  simp only [parity, h]

omit [Fintype V] in
lemma flip_parity {U : Finset V} (v0 : U) (s : U → Bool) :
    parity U (extend (Function.update s v0 (!s v0))) = !parity U (extend s) := by
  have he : extend (Function.update s v0 (!s v0)) = fun v => extend s v ^^ decide (v = v0.1) := by
    funext v
    by_cases hv : v ∈ U
    · by_cases h0 : v = v0.1
      · subst h0
        simp [extend, hv]
      · have hne : (⟨v,hv⟩ : U) ≠ v0 := fun h => h0 (by rw [← h])
        simp [extend, hv, h0, hne]
    · have h0 : v ≠ v0.1 := fun h => hv (h ▸ v0.2)
      simp [extend, hv, h0]
  rw [he, sum_xor]
  have hp : parity U (fun v => decide (v = v0.1)) = true := by
    have hs : ∑ v ∈ U, (decide (v = v0.1)).toNat = 1 := by
      rw [sum_eq_single_of_mem v0.1 v0.2]
      · simp
      · intro w _ hw; simp [hw]
    simp [parity, hs]
  rw [hp]; cases parity U (extend s) <;> rfl

omit [Fintype V] in
/-- Exactly half of the local assignments on a nonempty scope have a given parity. -/
lemma half {U : Finset V} (v0 : U) (c : Bool) :
    (univ.filter fun s : U → Bool => parity U (extend s) = c).card * 2 = 2 ^ U.card := by
  let fl : (U → Bool) → (U → Bool) := fun s => Function.update s v0 (!s v0)
  have inv : ∀ s, fl (fl s) = s := by
    intro s; funext w
    by_cases hw : w = v0
    · subst hw; simp [fl]
    · simp [fl, hw]
  have hsame : ∀ c : Bool, (univ.filter fun s : U → Bool => parity U (extend s) = c).card =
      (univ.filter fun s : U → Bool => parity U (extend s) = !c).card := by
    intro c
    refine card_nbij' fl fl ?_ ?_ (fun s _ => inv s) (fun s _ => inv s)
    · intro s hs
      rw [mem_coe, mem_filter] at hs ⊢
      exact ⟨mem_univ _, by rw [flip_parity, hs.2]⟩
    · intro s hs
      rw [mem_coe, mem_filter] at hs ⊢
      exact ⟨mem_univ _, by rw [flip_parity, hs.2, Bool.not_not]⟩
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (U → Bool)))
    (fun s => parity U (extend s) = c)
  have hneg : (univ.filter fun s : U → Bool => ¬ parity U (extend s) = c) =
      univ.filter fun s => parity U (extend s) = !c := by
    refine filter_congr fun s _ => ?_
    cases c <;> simp
  rw [hneg, ← hsame c, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hsum
  omega

omit [Fintype V] in
lemma four {U : Finset V} (hU : U.card = 3) (c : Bool) :
    (univ.filter fun s : U → Bool => parity U (extend s) = c).card = 4 := by
  obtain ⟨v, hv⟩ : U.Nonempty := card_pos.mp (by rw [hU]; norm_num)
  have h := half (⟨v,hv⟩ : U) c
  rw [hU] at h
  omega

/-- Patterns that satisfy their equation with right-hand side `b`. -/
def accept (S : I → Finset V) (b : Cube I) : Finset (Pattern S) :=
  univ.filter fun p => parity (S p.1) (extend p.2) = b p.1

/-- Patterns that violate their equation. As clauses, the four patterns of an equation say
together that the values on its scope satisfy it. -/
def reject (S : I → Finset V) (b : Cube I) : Finset (Pattern S) :=
  univ.filter fun p => parity (S p.1) (extend p.2) ≠ b p.1

omit [Fintype V] [DecidableEq I] in
lemma card_accept {S : I → Finset V} (h3 : ∀ i, (S i).card = 3) (b : Cube I) :
    (accept S b).card = 4 * Fintype.card I := by
  have he : accept S b = univ.sigma fun i =>
      univ.filter fun s : S i → Bool => parity (S i) (extend s) = b i := by
    ext ⟨i, s⟩; simp [accept]
  rw [he, card_sigma, sum_congr rfl fun i _ => four (h3 i) (b i), sum_const, card_univ,
    smul_eq_mul, mul_comm]

omit [Fintype V] [DecidableEq I] in
lemma card_reject {S : I → Finset V} (h3 : ∀ i, (S i).card = 3) (b : Cube I) :
    (reject S b).card = 4 * Fintype.card I := by
  have he : reject S b = univ.sigma fun i =>
      univ.filter fun s : S i → Bool => parity (S i) (extend s) = !b i := by
    ext ⟨i, s⟩
    simp only [reject, mem_filter, mem_univ, true_and, mem_sigma]
    cases b i <;> simp
  rw [he, card_sigma, sum_congr rfl fun i _ => four (h3 i) (!b i), sum_const, card_univ,
    smul_eq_mul, mul_comm]

/-! ### The conflict graph -/

/-- Two different patterns conflict if they belong to the same equation, or give different
values to a common variable. -/
def conflict (S : I → Finset V) : SimpleGraph (Pattern S) where
  Adj p q := p ≠ q ∧
    (p.1 = q.1 ∨ ∃ v, ∃ h1 : v ∈ S p.1, ∃ h2 : v ∈ S q.1, p.2 ⟨v,h1⟩ ≠ q.2 ⟨v,h2⟩)
  symm := by
    constructor
    rintro p q ⟨hne, h | ⟨v,h1,h2,h⟩⟩
    · exact ⟨Ne.symm hne, Or.inl h.symm⟩
    · exact ⟨Ne.symm hne, Or.inr ⟨v,h2,h1,Ne.symm h⟩⟩
  loopless := by
    constructor
    intro p h
    exact h.1 rfl

/-- The local assignments of `y`, one for each equation. -/
def code (S : I → Finset V) (y : Cube V) : Finset (Pattern S) :=
  univ.image fun i => (⟨i, restrict S y i⟩ : Pattern S)

omit [Fintype V] [DecidableEq V] in
lemma code_independent (S : I → Finset V) (y : Cube V) :
    IsIndependentSet (conflict S) (code S y) := by
  intro p hp q hq hadj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  obtain ⟨hne, h | ⟨v,h1,h2,h⟩⟩ := hadj
  · dsimp only at h; subst h; exact hne rfl
  · exact h rfl

omit [Fintype V] in
/-- Every independent set consists of local assignments of one global assignment. -/
lemma dominated (S : I → Finset V) {J : Finset (Pattern S)}
    (hJ : IsIndependentSet (conflict S) J) : ∃ y, J ⊆ code S y := by
  let y : Cube V := fun v => decide (∃ q ∈ J, ∃ h : v ∈ S q.1, q.2 ⟨v,h⟩ = true)
  have key : ∀ p ∈ J, ∀ v (hv : v ∈ S p.1), y v = p.2 ⟨v,hv⟩ := by
    intro p hp v hv
    cases hpv : p.2 ⟨v,hv⟩
    · simp only [y, decide_eq_false_iff_not, not_exists, not_and]
      intro q hq h hqv
      have hne : q ≠ p := by
        rintro rfl
        exact absurd (hqv.symm.trans hpv) (by decide)
      exact hJ q hq p hp ⟨hne, Or.inr ⟨v, h, hv, by rw [hqv, hpv]; decide⟩⟩
    · simp only [y, decide_eq_true_eq]
      exact ⟨p, hp, hv, hpv⟩
  refine ⟨y, ?_⟩
  rintro ⟨i, s⟩ hp
  have hs : restrict S y i = s := funext fun ⟨v, hv⟩ => key _ hp v hv
  exact mem_image.mpr ⟨i, mem_univ _, by rw [hs]⟩

omit [Fintype V] in
lemma code_accept (S : I → Finset V) (b : Cube I) (y : Cube V) :
    ((code S y ∩ accept S b).card : ℝ) = sat S b y := by
  have he : code S y ∩ accept S b = (univ.filter fun i => b i = parity (S i) y).image
      (fun i => (⟨i, restrict S y i⟩ : Pattern S)) := by
    ext p
    simp only [code, accept, mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, hp⟩
      exact ⟨i, by simpa [parity_restrict, eq_comm] using hp, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, by simpa [parity_restrict, eq_comm] using hi⟩
  rw [he, card_image_of_injective _ (fun i j h => (Sigma.mk.inj_iff.mp h).1), sat]

/-- The complement of the local assignments of `y`. -/
def cover (S : I → Finset V) (y : Cube V) : Finset (Pattern S) := univ \ code S y

omit [Fintype V] in
lemma cover_isVertexCover (S : I → Finset V) (y : Cube V) :
    IsVertexCover (conflict S) (cover S y) := by
  intro a b hadj
  by_contra h
  simp only [cover, mem_sdiff, mem_univ, true_and, not_not, not_or] at h
  exact code_independent S y a h.1 b h.2 hadj

omit [Fintype V] in
lemma compl_independent (S : I → Finset V) {U : Finset (Pattern S)}
    (hU : IsVertexCover (conflict S) U) : IsIndependentSet (conflict S) (univ \ U) := by
  intro a ha b hb hadj
  simp only [mem_sdiff, mem_univ, true_and] at ha hb
  rcases hU a b hadj with h | h
  · exact ha h
  · exact hb h

omit [Fintype V] in
/-- The value of a vertex cover on `W` is the weight of `W` minus that of the complement. -/
lemma cover_value (S : I → Finset V) (U W : Finset (Pattern S)) :
    ((U ∩ W).card : ℝ) = W.card - ((univ \ U) ∩ W).card := by
  have h1 : (univ \ U) ∩ W = W \ U := by ext p; simp [and_comm]
  have h2 : U ∩ W = W ∩ U := inter_comm _ _
  have h := card_sdiff_add_card_inter W U
  rw [h1, h2]
  have h' : ((W \ U).card : ℝ) + (W ∩ U).card = W.card := by exact_mod_cast h
  linarith

/-! ### Clauses -/

/-- The number of clauses in `W` satisfied by `y`. The clause `p` is falsified exactly by the
assignments that agree with `p.2` on the scope `S p.1`. -/
def clauses (S : I → Finset V) (W : Finset (Pattern S)) (y : Cube V) : ℝ :=
  (W.filter fun p => restrict S y p.1 ≠ p.2).card

omit [Fintype V] in
lemma clauses_reject (S : I → Finset V) (b : Cube I) (y : Cube V) :
    clauses S (reject S b) y = (reject S b).card - viol S b y := by
  have he : (reject S b).filter (fun p => ¬ restrict S y p.1 ≠ p.2) =
      (univ.filter fun i => b i ≠ parity (S i) y).image
        (fun i => (⟨i, restrict S y i⟩ : Pattern S)) := by
    ext ⟨i, s⟩
    simp only [reject, mem_filter, mem_univ, true_and, not_not, mem_image]
    constructor
    · rintro ⟨hp, rfl⟩
      exact ⟨i, by rw [parity_restrict] at hp; exact Ne.symm hp, rfl⟩
    · rintro ⟨j, hj, he⟩
      cases he
      exact ⟨by rw [parity_restrict]; exact Ne.symm hj, rfl⟩
  have hc := card_filter_add_card_filter_not (s := reject S b) (fun p => restrict S y p.1 ≠ p.2)
  rw [he, card_image_of_injective _ (fun i j h => (Sigma.mk.inj_iff.mp h).1)] at hc
  have hc' : ((reject S b).filter (fun p => restrict S y p.1 ≠ p.2)).card + (viol S b y : ℝ) =
      (reject S b).card := by
    rw [viol]; exact_mod_cast hc
  rw [clauses]; linarith

/-! ### Optima -/

/-- The optimum of Max-3-XOR with right-hand side `b`. -/
def opt (S : I → Finset V) (b : Cube I) : ℝ := univ.sup' univ_nonempty (sat S b)

/-- The optimum of the clause weights `W`. -/
def clauseOpt (S : I → Finset V) (W : Finset (Pattern S)) : ℝ :=
  univ.sup' univ_nonempty (clauses S W)

omit [DecidableEq I] in
lemma sat_le_opt (S : I → Finset V) (b : Cube I) (y : Cube V) : sat S b y ≤ opt S b :=
  le_sup' _ (mem_univ y)

omit [DecidableEq I] in
lemma opt_le {S : I → Finset V} {b : Cube I} {t : ℝ} (h : ∀ y, sat S b y ≤ t) : opt S b ≤ t :=
  sup'_le _ _ fun y _ => h y

omit [Fintype I] [DecidableEq I] in
lemma clauses_le_opt (S : I → Finset V) (W : Finset (Pattern S)) (y : Cube V) :
    clauses S W y ≤ clauseOpt S W :=
  le_sup' _ (mem_univ y)

omit [Fintype I] [DecidableEq I] in
lemma clauseOpt_le {S : I → Finset V} {W : Finset (Pattern S)} {t : ℝ}
    (h : ∀ y, clauses S W y ≤ t) : clauseOpt S W ≤ t :=
  sup'_le _ _ fun y _ => h y

/-! ### Degree and size of the conflict graph -/

omit [Fintype V] [DecidableEq I] in
lemma card_patterns {S : I → Finset V} (h3 : ∀ i, (S i).card = 3) :
    Fintype.card (Pattern S) = 8 * Fintype.card I := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h3]
  rw [sum_const, card_univ, smul_eq_mul, mul_comm]; norm_num

omit [Fintype V] in
lemma bounded {S : I → Finset V} {L : ℕ} (h3 : ∀ i, (S i).card = 3)
    (hL : ∀ v, (univ.filter fun i => v ∈ S i).card = L) :
    Stable.Bounded (conflict S) (8 + 24*L) := by
  rintro ⟨i, s⟩
  have sub : (univ.filter fun q => (conflict S).Adj ⟨i,s⟩ q) ⊆
      (univ.filter fun q : Pattern S => q.1 = i) ∪
        (S i).biUnion (fun v => univ.filter fun q : Pattern S => v ∈ S q.1) := by
    intro q hq
    obtain ⟨_, h | ⟨v,h1,h2,_⟩⟩ := (mem_filter.mp hq).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v, h1, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
  have c1 : (univ.filter fun q : Pattern S => q.1 = i).card = 8 := by
    have he : (univ.filter fun q : Pattern S => q.1 = i) =
        ({i} : Finset I).sigma fun _ => univ := by
      ext ⟨j, t⟩; simp
    rw [he, card_sigma, sum_singleton, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, h3]; norm_num
  have c2 : ∀ v, (univ.filter fun q : Pattern S => v ∈ S q.1).card = 8*L := by
    intro v
    have he : (univ.filter fun q : Pattern S => v ∈ S q.1) =
        (univ.filter fun j => v ∈ S j).sigma fun _ => univ := by
      ext ⟨j, t⟩; simp
    rw [he, card_sigma]
    have h8 : ∀ j, (univ : Finset (S j → Bool)).card = 8 := by
      intro j; rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h3]; norm_num
    rw [sum_congr rfl fun j _ => h8 j, sum_const, hL, smul_eq_mul, mul_comm]
  calc (univ.filter fun q => (conflict S).Adj ⟨i,s⟩ q).card
      ≤ _ := card_le_card sub
    _ ≤ (univ.filter fun q : Pattern S => q.1 = i).card +
          ((S i).biUnion (fun v => univ.filter fun q : Pattern S => v ∈ S q.1)).card :=
        card_union_le _ _
    _ ≤ 8 + (S i).card * (8*L) :=
        add_le_add c1.le (card_biUnion_le_card_mul _ _ _ fun v _ => (c2 v).le)
    _ = 8 + 24*L := by rw [h3]; ring

end CSP
