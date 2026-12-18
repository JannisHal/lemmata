module

public import Lemmata.BoundedIndependence.CSP.SetCover
public import Lemmata.BoundedIndependence.CSP.Guarantees
public import Mathlib

/-!
# Main Theorem 3 with one system matrix for all problems

The lower bounds of `CSP` take one fixed system per problem and guarantee. Here they are run on
one host family: a good host whose far set is large enough for every guarantee at once, and the
rank bound of every shift on that host. The proofs on a given host are those of `CSP`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical

namespace CSP

/-- The rank bound of `CSP.engine` on any good host with independence ratio `κ₀`. -/
theorem engine_at {L : ℕ} {κ₀ η : ℝ} (hL : 0 < L) (hκ₀ : 0 < κ₀) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) {δ : ℝ} (S : Fin (L*n) → Finset (Fin (3*n)))
      (D : Finset (Fin (L*n))), GoodHost L n κ₀ δ S D → N₀ ≤ n →
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤
          sdpRank (fun x y => miss η (evaluate S y) (translate S (word D) x)) := by
  obtain ⟨c,u,δ',hc,hu,hδ',hg,N₀,h₀⟩ :=
    Local.parameters (k := 1) (γ := 0) (β := η) (κ := κ₀) hη hκ₀
  refine ⟨c*L, by positivity, N₀, fun n δ S D g hn => ?_⟩
  obtain ⟨d,hd,hi⟩ := g.independent
  have hLn : N₀ ≤ L*n := hn.trans (Nat.le_mul_of_pos_left n hL)
  obtain ⟨hkd,hr⟩ := h₀ (L*n) hLn d hd
  have hpos : 0 < L*n := by have := g.large; omega
  have : Nonempty (Fin (L*n)) := ⟨⟨0, hpos⟩⟩
  have hg' : u + δ' ≤ η := by norm_num at hg; linarith
  have hrank := rank S (word D) hi hkd hu hδ'.le hg' (c := Real.exp (c*((L*n : ℕ) : ℝ)))
    (fun r h => hr r h)
  have he : c * ((L*n : ℕ) : ℝ) = c*L*n := by push_cast; ring
  rwa [he] at hrank

section OnHost
variable {L n : ℕ} {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))} {κ : ℝ}

/-- `CSP.xor_guarantees` on a given host. -/
theorem xor_guarantees_at {s c : ℝ} (hs : 1/2 < s) (hc : c < 1) (hS : System L n S)
    (hpos : 0 < L*n) (hfar : (1 - s) * ((L*n : ℕ) : ℝ) < D.card)
    (hdist : Distance S (word D) D.card)
    (hrank : (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ sdpRank (fun x y =>
      miss (1 - c) (evaluate S y) (translate S (word D) x))) :
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
      fcSDP 1 (sat S) (fun _ => c * ((L*n : ℕ) : ℝ)) (fun _ => s * ((L*n : ℕ) : ℝ)) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
      fcLP 1 (sat S) (fun _ => c * ((L*n : ℕ) : ℝ)) (fun _ => s * ((L*n : ℕ) : ℝ)) := by
  have hδ : 1 - s < 1/2 := by linarith
  have hη : 0 < 1 - c := by linarith
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  have sound : ∀ x, IsSoundInstance 1 (sat S) (fun _ => s * m) (translate S (word D) x) := by
    intro x y
    have := sat_far hdist x y
    simp only [one_mul]
    nlinarith
  let M := problemSlack 1 (sat S) (fun _ => c * m) (fun _ => s * m)
  have key : sdpRank (fun x y => miss (1 - c) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank M := by
    refine reduce M (fun x => ⟨translate S (word D) x, sound x⟩) id _ (s := m) hm0
      (fun _ => 0) (fun _ => le_rfl) ?_
    intro x y
    rw [miss_far]
    simp only [M, problemSlack, one_mul, id]
    rw [sat_eq]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [Proof.fcSDP_eq one_ne_zero]; exact hrank.trans key
  · rw [Proof.fcLP_eq one_ne_zero]; exact (hrank.trans key).trans (Proof.sdpRank_le_lpRank M)

/-- `CSP.xor_bounds` on a given host. -/
theorem xor_bounds_at {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) (hS : System L n S) (hpos : 0 < L*n)
    (hfar : (3/4 - 1/(2*α)) * ((L*n : ℕ) : ℝ) < D.card) (hdist : Distance S (word D) D.card)
    (hrank : (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ sdpRank (fun x y =>
      miss (1 - α*(1-(3/4 - 1/(2*α)))) (evaluate S y) (translate S (word D) x))) :
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDP 1 (sat S) (fun b => α * opt S b) (opt S) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcLP 1 (sat S) (fun b => α * opt S b) (opt S) := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 3/4 - 1/(2*α) with hδdef
  have hδ : δ < 1/2 := by
    have : 1/4 < 1/(2*α) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hη : 0 < 1 - α*(1-δ) := by
    have : α*(1-δ) = α/4 + 1/2 := by rw [hδdef]; field_simp; ring
    linarith
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  have sound : ∀ b, IsSoundInstance 1 (sat S) (opt S) b := fun b y => by
    simpa only [one_mul] using sat_le_opt S b y
  let M := problemSlack 1 (sat S) (fun b => α * opt S b) (opt S)
  have hopt : ∀ x, opt S (translate S (word D) x) ≤ m - D.card :=
    fun x => opt_le fun y => sat_far hdist x y
  have key : sdpRank (fun x y => miss (1 - α*(1-δ)) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank M := by
    refine reduce M (fun x => ⟨translate S (word D) x, sound _⟩) id _ (s := m) hm0
      (fun x => α * ((1 - δ) - opt S (translate S (word D) x) / m)) ?_ ?_
    · intro x
      apply mul_nonneg ha.le
      rw [sub_nonneg, div_le_iff₀ hm0]
      nlinarith [hopt x]
    · intro x y
      rw [miss_far]
      simp only [M, problemSlack, one_mul, id]
      rw [sat_eq]
      field_simp
      ring
  refine ⟨?_, ?_⟩
  · rw [Proof.fcSDP_eq one_ne_zero]; exact hrank.trans key
  · rw [Proof.fcLP_eq one_ne_zero]; exact (hrank.trans key).trans (Proof.sdpRank_le_lpRank M)

/-- `CSP.sat_guarantees` on a given host. -/
theorem sat_guarantees_at {s c : ℝ} (hs : 7/8 < s) (hc : c < 1) (hS : System L n S)
    (hpos : 0 < L*n) (hfar : (4*(1 - s)) * ((L*n : ℕ) : ℝ) < D.card)
    (hdist : Distance S (word D) D.card)
    (hrank : (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ sdpRank (fun x y =>
      miss (4*(1 - c)) (evaluate S y) (translate S (word D) x))) :
    Fintype.card (Pattern S) = 8*(L*n) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDP 1 (clauses S) (fun W => c * W.card) (fun W => s * W.card) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcLP 1 (clauses S) (fun W => c * W.card) (fun W => s * W.card) := by
  have hδ : 4*(1 - s) < 1/2 := by linarith
  have hη : 0 < 4*(1 - c) := by linarith
  have hcard : ∀ b, (reject S b).card = 4*(L*n) := fun b => by
    rw [card_reject hS.triple, Fintype.card_fin]
  refine ⟨by rw [card_patterns hS.triple, Fintype.card_fin], ?_⟩
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  have hW : ∀ x, ((reject S (translate S (word D) x)).card : ℝ) = 4*m := fun x => by
    rw [hcard, hm]; push_cast; ring
  have hval : ∀ x y, clauses S (reject S (translate S (word D) x)) y =
      4*m - viol S (translate S (word D) x) y := fun x y => by
    rw [clauses_reject, hcard, hm]; push_cast; ring
  have sound : ∀ x, IsSoundInstance 1 (clauses S) (fun W => s * W.card)
      (reject S (translate S (word D) x)) := by
    intro x y
    have : (D.card : ℝ) ≤ viol S (translate S (word D) x) y := by
      exact_mod_cast far_viol hdist x y
    simp only [one_mul]
    rw [hval, hW]
    nlinarith
  let M := problemSlack 1 (clauses S) (fun W => c * W.card) (fun W => s * W.card)
  have key : sdpRank (fun x y => miss (4*(1 - c)) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank M := by
    refine reduce M (fun x => ⟨reject S (translate S (word D) x), sound x⟩) id _ (s := m) hm0
      (fun _ => 0) (fun _ => le_rfl) ?_
    intro x y
    rw [miss_far]
    simp only [M, problemSlack, one_mul, id]
    rw [hval, hW]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [Proof.fcSDP_eq one_ne_zero]; exact hrank.trans key
  · rw [Proof.fcLP_eq one_ne_zero]; exact (hrank.trans key).trans (Proof.sdpRank_le_lpRank M)

/-- `CSP.sat_bounds` on a given host. -/
theorem sat_bounds_at {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 8/7) (hS : System L n S) (hpos : 0 < L*n)
    (hfar : (9/4 - 2/α) * ((L*n : ℕ) : ℝ) < D.card) (hdist : Distance S (word D) D.card)
    (hrank : (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ sdpRank (fun x y =>
      miss (4 - α*(4-(9/4 - 2/α))) (evaluate S y) (translate S (word D) x))) :
    Fintype.card (Pattern S) = 8*(L*n) ∧ (∀ b, (reject S b).card = 4*(L*n)) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDP 1 (clauses S) (fun W => α * clauseOpt S W) (clauseOpt S) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcLP 1 (clauses S) (fun W => α * clauseOpt S W) (clauseOpt S) := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 9/4 - 2/α with hδdef
  have hδ : δ < 1/2 := by
    have : 7/4 < 2/α := by rw [lt_div_iff₀ ha]; linarith
    linarith
  have hη : 0 < 4 - α*(4-δ) := by
    have : α*(4-δ) = 7*α/4 + 2 := by rw [hδdef]; field_simp; ring
    linarith
  have hcard : ∀ b, (reject S b).card = 4*(L*n) := fun b => by
    rw [card_reject hS.triple, Fintype.card_fin]
  refine ⟨by rw [card_patterns hS.triple, Fintype.card_fin],hcard,?_⟩
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  have hval : ∀ x y, clauses S (reject S (translate S (word D) x)) y =
      4*m - viol S (translate S (word D) x) y := fun x y => by
    rw [clauses_reject, hcard, hm]; push_cast; ring
  have sound : ∀ W, IsSoundInstance 1 (clauses S) (clauseOpt S) W := fun W y => by
    simpa only [one_mul] using clauses_le_opt S W y
  let M := problemSlack 1 (clauses S) (fun W => α * clauseOpt S W) (clauseOpt S)
  have hopt : ∀ x, clauseOpt S (reject S (translate S (word D) x)) ≤ 4*m - D.card := by
    intro x
    refine clauseOpt_le fun y => ?_
    rw [hval]
    have : (D.card : ℝ) ≤ viol S (translate S (word D) x) y := by exact_mod_cast far_viol hdist x y
    linarith
  have key : sdpRank (fun x y => miss (4 - α*(4-δ)) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank M := by
    refine reduce M (fun x => ⟨reject S (translate S (word D) x), sound _⟩) id _ (s := m) hm0
      (fun x => α * ((4 - δ) - clauseOpt S (reject S (translate S (word D) x)) / m)) ?_ ?_
    · intro x
      apply mul_nonneg ha.le
      rw [sub_nonneg, div_le_iff₀ hm0]
      nlinarith [hopt x]
    · intro x y
      rw [miss_far]
      simp only [M, problemSlack, one_mul, id]
      rw [hval]
      field_simp
      ring
  refine ⟨?_, ?_⟩
  · rw [Proof.fcSDP_eq one_ne_zero]; exact hrank.trans key
  · rw [Proof.fcLP_eq one_ne_zero]; exact (hrank.trans key).trans (Proof.sdpRank_le_lpRank M)

/-- `CSP.stable_bounds` on a given host. -/
theorem stable_bounds_at {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) (hS : System L n S) (hpos : 0 < L*n)
    (hfar : (3/4 - 1/(2*α)) * ((L*n : ℕ) : ℝ) < D.card) (hdist : Distance S (word D) D.card)
    (hrank : (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ sdpRank (fun x y =>
      miss (1 - α*(1-(3/4 - 1/(2*α)))) (evaluate S y) (translate S (word D) x))) :
    Fintype.card (Pattern S) = 8*(L*n) ∧ Stable.Bounded (conflict S) (8 + 24*L) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ Stable.fcSD (conflict S) α ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcIndependentSet (conflict S) α := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 3/4 - 1/(2*α) with hδdef
  have hδ : δ < 1/2 := by
    have : 1/4 < 1/(2*α) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hη : 0 < 1 - α*(1-δ) := by
    have : α*(1-δ) = α/4 + 1/2 := by rw [hδdef]; field_simp; ring
    linarith
  refine ⟨by rw [card_patterns hS.triple, Fintype.card_fin],
    bounded hS.triple hS.regular,?_⟩
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  let G := conflict S
  let W := fun x => accept S (translate S (word D) x)
  have hopt : ∀ x, independentSetOpt G (W x) ≤ m - D.card :=
    fun x => Stable.upper G fun s => independent_far hdist x s.2
  have key : sdpRank (fun x y => miss (1 - α*(1-δ)) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank (Stable.table G α) := by
    refine reduce (Stable.table G α) W (fun y => ⟨code S y, code_independent S y⟩) _
      (s := m) hm0 (fun x => α * ((1 - δ) - independentSetOpt G (W x) / m)) ?_ ?_
    · intro x
      apply mul_nonneg ha.le
      rw [sub_nonneg, div_le_iff₀ hm0]
      nlinarith [hopt x]
    · intro x y
      rw [miss_far]
      simp only [Stable.table, Stable.value]
      rw [code_accept, sat_eq]
      field_simp
      ring
  have hc := Stable.certificates G α
  exact ⟨(hrank.trans key).trans hc.1, ((hrank.trans key).trans hc.1).trans hc.2⟩

/-- `CSP.cover_bounds` on a given host. -/
theorem cover_bounds_at {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 7/6) (hS : System L n S) (hpos : 0 < L*n)
    (hfar : (3*α/2 - 5/4) * ((L*n : ℕ) : ℝ) < D.card) (hdist : Distance S (word D) D.card)
    (hrank : (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ sdpRank (fun x y =>
      miss ((3+(3*α/2 - 5/4))/α - 3) (evaluate S y) (translate S (word D) x))) :
    Fintype.card (Pattern S) = 8*(L*n) ∧ Stable.Bounded (conflict S) (8 + 24*L) ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDCover (conflict S) α ∧
    (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcVertexCover (conflict S) α := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 3*α/2 - 5/4 with hδdef
  have hδ : δ < 1/2 := by rw [hδdef]; linarith
  have hη : 0 < (3+δ)/α - 3 := by
    rw [sub_pos, lt_div_iff₀ ha, hδdef]; linarith
  refine ⟨by rw [card_patterns hS.triple, Fintype.card_fin],
    bounded hS.triple hS.regular,?_⟩
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  let G := conflict S
  let W := fun x => accept S (translate S (word D) x)
  have hW : ∀ x, ((W x).card : ℝ) = 4*m := fun x => by
    simp only [W]; rw [card_accept hS.triple, Fintype.card_fin, hm]; push_cast; ring
  have hopt : ∀ x, 3*m + D.card ≤ vertexCoverOpt G (W x) := by
    intro x
    obtain ⟨U, hU, hUeq⟩ := exists_vertexCover_eq G (W x)
    rw [← hUeq, cover_value S U (W x), hW x]
    have := independent_far hdist x (compl_independent S hU)
    linarith
  have hcover : ∀ x y, coverValue G (W x) ⟨cover S y, cover_isVertexCover S y⟩ =
      3*m + viol S (translate S (word D) x) y := by
    intro x y
    simp only [coverValue]
    rw [cover_value S (cover S y) (W x), hW x]
    have hc : univ \ cover S y = code S y := by simp [cover]
    rw [hc, code_accept, sat_eq]
    ring
  have key : sdpRank (fun x y => miss ((3+δ)/α - 3) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank (coverTable G α) := by
    refine reduce (coverTable G α) W (fun y => ⟨cover S y, cover_isVertexCover S y⟩) _
      (s := m) hm0 (fun x => (vertexCoverOpt G (W x) - (3+δ)*m) / (α*m)) ?_ ?_
    · intro x
      apply div_nonneg _ (by positivity)
      nlinarith [hopt x]
    · intro x y
      rw [miss_far]
      simp only [coverTable]
      rw [hcover]
      field_simp
      ring
  have hc := coverCertificates G α
  exact ⟨(hrank.trans key).trans hc.1, ((hrank.trans key).trans hc.1).trans hc.2⟩

end OnHost

/-- **Main Theorem 3 (Appendix A) with one system matrix.** For all guarantees and factors in
the stated ranges there are `L`, `κ > 0` and, for all large `n`, one system `S` of `L n`
equations on `3 n` variables (`CSP.System`) such that all of the following need linear and
semidefinite formulations of size at least `exp(κ n)`: Max-E3-LIN-2 with system `S` and
guarantees `(c₁, s₁)`, and at the factor `α₂`; Max-3-SAT on the `8 L n` clauses of the scopes
with guarantees `(c₃, s₃)`, and at the factor `α₄`; maximum-weight stable set with zero-one
weights on the conflict graph of `S`, of maximum degree at most `8 + 24 L`, at the factor `α₅`;
minimum-weight vertex cover on it at the factor `α₆`; and set cover with the stars of that graph
(frequency two) and hitting its edges at the factor `α₇`. -/
theorem csp_one_matrix {s₁ c₁ α₂ s₃ c₃ α₄ α₅ α₆ α₇ : ℝ}
    (hs₁ : 1/2 < s₁) (hc₁ : c₁ < 1) (h₂ : 1 ≤ α₂) (h₂' : α₂ < 2)
    (hs₃ : 7/8 < s₃) (hc₃ : c₃ < 1) (h₄ : 1 ≤ α₄) (h₄' : α₄ < 8/7)
    (h₅ : 1 ≤ α₅) (h₅' : α₅ < 2) (h₆ : 1 ≤ α₆) (h₆' : α₆ < 7/6) (h₇ : 1 ≤ α₇) (h₇' : α₇ < 7/6) :
    ∃ (L : ℕ) (κ : ℝ), 0 < L ∧ 0 < κ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        Fintype.card (Pattern S) = 8*(L*n) ∧ Stable.Bounded (conflict S) (8 + 24*L) ∧
        (∀ e, (univ.filter fun v => e ∈ star (conflict S) v).card = 2) ∧
        -- Max-E3-LIN-2: guarantees, and a factor
        ((⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcSDP 1 (sat S) (fun _ => c₁ * ((L*n : ℕ) : ℝ)) (fun _ => s₁ * ((L*n : ℕ) : ℝ)) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcLP 1 (sat S) (fun _ => c₁ * ((L*n : ℕ) : ℝ)) (fun _ => s₁ * ((L*n : ℕ) : ℝ))) ∧
        ((⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDP 1 (sat S) (fun b => α₂ * opt S b) (opt S) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcLP 1 (sat S) (fun b => α₂ * opt S b) (opt S)) ∧
        -- Max-3-SAT on the clauses of the scopes: guarantees, and a factor
        ((⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcSDP 1 (clauses S) (fun W => c₃ * W.card) (fun W => s₃ * W.card) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcLP 1 (clauses S) (fun W => c₃ * W.card) (fun W => s₃ * W.card)) ∧
        ((∀ b, (reject S b).card = 4*(L*n)) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcSDP 1 (clauses S) (fun W => α₄ * clauseOpt S W) (clauseOpt S) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcLP 1 (clauses S) (fun W => α₄ * clauseOpt S W) (clauseOpt S)) ∧
        -- stable set and vertex cover on the conflict graph
        ((⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ Stable.fcSD (conflict S) α₅ ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcIndependentSet (conflict S) α₅) ∧
        ((⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDCover (conflict S) α₆ ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcVertexCover (conflict S) α₆) ∧
        -- set cover with sets of frequency two, and hitting the edges
        ((⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDSetCover (star (conflict S)) α₇ ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSetCover (star (conflict S)) α₇ ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcSDHitting (conflict S).edgeSet α₇ ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ fcHitting (conflict S).edgeSet α₇) := by
  -- the far fractions and shifts of the seven parts
  have ha₂ : 0 < α₂ := by linarith
  have ha₄ : 0 < α₄ := by linarith
  have ha₅ : 0 < α₅ := by linarith
  have ha₆ : 0 < α₆ := by linarith
  have ha₇ : 0 < α₇ := by linarith
  have hd₂ : 3/4 - 1/(2*α₂) < 1/2 := by
    have : 1/4 < 1/(2*α₂) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hd₄ : 9/4 - 2/α₄ < 1/2 := by
    have : 7/4 < 2/α₄ := by rw [lt_div_iff₀ ha₄]; linarith
    linarith
  have hd₅ : 3/4 - 1/(2*α₅) < 1/2 := by
    have : 1/4 < 1/(2*α₅) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hd₆ : 3*α₆/2 - 5/4 < 1/2 := by linarith
  have hd₇ : 3*α₇/2 - 5/4 < 1/2 := by linarith
  have he₂ : 0 < 1 - α₂*(1-(3/4 - 1/(2*α₂))) := by
    have : α₂*(1-(3/4 - 1/(2*α₂))) = α₂/4 + 1/2 := by field_simp; ring
    linarith
  have he₄ : 0 < 4 - α₄*(4-(9/4 - 2/α₄)) := by
    have : α₄*(4-(9/4 - 2/α₄)) = 7*α₄/4 + 2 := by field_simp; ring
    linarith
  have he₅ : 0 < 1 - α₅*(1-(3/4 - 1/(2*α₅))) := by
    have : α₅*(1-(3/4 - 1/(2*α₅))) = α₅/4 + 1/2 := by field_simp; ring
    linarith
  have he₆ : 0 < (3+(3*α₆/2 - 5/4))/α₆ - 3 := by
    rw [sub_pos, lt_div_iff₀ ha₆]; linarith
  have he₇ : 0 < (3+(3*α₇/2 - 5/4))/α₇ - 3 := by
    rw [sub_pos, lt_div_iff₀ ha₇]; linarith
  -- one host family, far enough for every part
  set δ := max (max (max (1 - s₁) (3/4 - 1/(2*α₂))) (max (4*(1 - s₃)) (9/4 - 2/α₄)))
    (max (max (3/4 - 1/(2*α₅)) (3*α₆/2 - 5/4)) (3*α₇/2 - 5/4)) with hδ
  have hδ' : δ < 1/2 := by
    rw [hδ]
    refine max_lt (max_lt (max_lt (by linarith) hd₂) (max_lt (by linarith) hd₄))
      (max_lt (max_lt hd₅ hd₆) hd₇)
  obtain ⟨L, hL, κ₀, hκ₀, N, hN⟩ := simultaneous δ hδ'
  obtain ⟨k₁, hk₁, N₁, r₁⟩ := engine_at (η := 1 - c₁) hL hκ₀ (by linarith)
  obtain ⟨k₂, hk₂, N₂, r₂⟩ := engine_at hL hκ₀ he₂
  obtain ⟨k₃, hk₃, N₃, r₃⟩ := engine_at (η := 4*(1 - c₃)) hL hκ₀ (by linarith)
  obtain ⟨k₄, hk₄, N₄, r₄⟩ := engine_at hL hκ₀ he₄
  obtain ⟨k₅, hk₅, N₅, r₅⟩ := engine_at hL hκ₀ he₅
  obtain ⟨k₆, hk₆, N₆, r₆⟩ := engine_at hL hκ₀ he₆
  obtain ⟨k₇, hk₇, N₇, r₇⟩ := engine_at hL hκ₀ he₇
  set κ := min (min (min k₁ k₂) (min k₃ k₄)) (min (min k₅ k₆) k₇) with hκdef
  have hκ : 0 < κ := by
    rw [hκdef]
    exact lt_min (lt_min (lt_min hk₁ hk₂) (lt_min hk₃ hk₄)) (lt_min (lt_min hk₅ hk₆) hk₇)
  have hκ₁ : κ ≤ k₁ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hκ₂ : κ ≤ k₂ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hκ₃ : κ ≤ k₃ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hκ₄ : κ ≤ k₄ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hκ₅ : κ ≤ k₅ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hκ₆ : κ ≤ k₆ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  have hκ₇ : κ ≤ k₇ := by rw [hκdef]; simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨L, κ, hL, hκ, max (max (max N N₁) (max N₂ N₃)) (max (max N₄ N₅) (max N₆ N₇)),
    fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hnN, hn₁⟩, hn₂, hn₃⟩, ⟨hn₄, hn₅⟩, hn₆, hn₇⟩ := hn
  obtain ⟨S, D, g⟩ := hN n hnN
  have hS : System L n S := ⟨g.triple, g.regular, g.parts, g.simple⟩
  have hpos : 0 < L*n := by have := g.large; omega
  have hdist := g.nearest D Subset.rfl
  have hm : (0:ℝ) ≤ ((L*n : ℕ) : ℝ) := Nat.cast_nonneg _
  have far (δ' : ℝ) (h : δ' ≤ δ) : δ' * ((L*n : ℕ) : ℝ) < D.card :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hm) g.far
  have mono {k : ℝ} (hk : κ ≤ k) {M : ℕ∞} (h : (⌈Real.exp (k*n)⌉₊ : ℕ∞) ≤ M) :
      (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤ M := by
    refine le_trans ?_ h
    exact_mod_cast Nat.ceil_mono (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg n)))
  have p₁ := xor_guarantees_at hs₁ hc₁ hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₁ (r₁ n S D g hn₁))
  have p₂ := xor_bounds_at h₂ h₂' hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₂ (r₂ n S D g hn₂))
  have p₃ := sat_guarantees_at hs₃ hc₃ hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₃ (r₃ n S D g hn₃))
  have p₄ := sat_bounds_at h₄ h₄' hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₄ (r₄ n S D g hn₄))
  have p₅ := stable_bounds_at h₅ h₅' hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₅ (r₅ n S D g hn₅))
  have p₆ := cover_bounds_at h₆ h₆' hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₆ (r₆ n S D g hn₆))
  have p₇ := cover_bounds_at h₇ h₇' hS hpos (far _ (by rw [hδ]; simp only [le_max_iff,
    le_refl, true_or, or_true])) hdist (mono hκ₇ (r₇ n S D g hn₇))
  obtain ⟨e1, e2⟩ := fcSetCover_star (conflict S) α₇
  obtain ⟨e3, e4⟩ := fcHitting_edgeSet (conflict S) α₇
  exact ⟨S, hS, p₅.1, p₅.2.1, star_frequency (conflict S), p₁, p₂, p₃.2, p₄.2, p₅.2.2,
    p₆.2.2, e2 ▸ p₇.2.2.1, e1 ▸ p₇.2.2.2, e4 ▸ p₇.2.2.1, e3 ▸ p₇.2.2.2⟩

end CSP

end Lemmata.BoundedIndependence
