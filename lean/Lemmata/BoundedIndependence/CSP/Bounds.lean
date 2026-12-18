module

public import Lemmata.BoundedIndependence.CSP.Problems
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Common LP and real SDP lower bounds on one fixed system of equations for each size:
Max-3-XOR, Max-3-SAT on the clauses of the scopes, and stable set and vertex cover with
zero-one weights on the conflict graph. The hard objectives come from one far word. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace CSP

/-- A fixed system of `L*n` distinct equations on `3n` variables. Every equation has three
variables, one from each of three parts of size `n`, and every variable occurs in exactly
`L` equations. -/
structure System (L n : ℕ) (S : Fin (L*n) → Finset (Fin (3*n))) : Prop where
  triple : ∀ i, (S i).card = 3
  regular : ∀ v, (univ.filter fun i => v ∈ S i).card = L
  parts : ∃ ω, S = Draw.row ω
  simple : Function.Injective S

/-- One system per size with a far word, and an exponential lower bound for the PSD rank
of its shifted violation counts. -/
theorem engine {δ η : ℝ} (hδ : δ < 1/2) (hη : 0 < η) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (S : Fin (L*n) → Finset (Fin (3*n))) (D : Finset (Fin (L*n))),
        System L n S ∧ 0 < L*n ∧ δ * ((L*n : ℕ) : ℝ) < D.card ∧
        Distance S (word D) D.card ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤
          sdpRank (fun x y => miss η (evaluate S y) (translate S (word D) x)) := by
  obtain ⟨L,hL,κ,hκ,N,hN⟩ := simultaneous δ hδ
  obtain ⟨c,u,δ',hc,hu,hδ',hg,N₀,h₀⟩ :=
    Local.parameters (k := 1) (γ := 0) (β := η) (κ := κ) hη hκ
  refine ⟨L, c*L, hL, by positivity, max N N₀, fun n hn => ?_⟩
  obtain ⟨S,D,g⟩ := hN n (le_of_max_le_left hn)
  obtain ⟨d,hd,hi⟩ := g.independent
  have hLn : N₀ ≤ L*n := (le_of_max_le_right hn).trans (Nat.le_mul_of_pos_left n hL)
  obtain ⟨hkd,hr⟩ := h₀ (L*n) hLn d hd
  have hpos : 0 < L*n := by have := g.large; omega
  have : Nonempty (Fin (L*n)) := ⟨⟨0, hpos⟩⟩
  refine ⟨S, D, ⟨g.triple,g.regular,g.parts,g.simple⟩, hpos, g.far, g.nearest D Subset.rfl, ?_⟩
  have hg' : u + δ' ≤ η := by norm_num at hg; linarith
  have hrank := rank S (word D) hi hkd hu hδ'.le hg' (c := Real.exp (c*((L*n : ℕ) : ℝ)))
    (fun r h => hr r h)
  have he : c * ((L*n : ℕ) : ℝ) = c*L*n := by push_cast; ring
  rwa [he] at hrank

section
variable {L n : ℕ} {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))}

lemma sat_far (hd : Distance S (word D) D.card) (x y : Cube (Fin (3*n))) :
    sat S (translate S (word D) x) y ≤ ((L*n : ℕ) : ℝ) - D.card := by
  have h1 := sat_add_viol S (translate S (word D) x) y
  have h2 : (D.card : ℝ) ≤ viol S (translate S (word D) x) y := by
    exact_mod_cast far_viol hd x y
  rw [Fintype.card_fin] at h1
  linarith

lemma sat_eq (x y : Cube (Fin (3*n))) :
    sat S (translate S (word D) x) y =
      ((L*n : ℕ) : ℝ) - viol S (translate S (word D) x) y := by
  have h1 := sat_add_viol S (translate S (word D) x) y
  rw [Fintype.card_fin] at h1
  linarith

lemma miss_far (η : ℝ) (x y : Cube (Fin (3*n))) :
    miss η (evaluate S y) (translate S (word D) x) =
      (((L*n : ℕ) : ℝ))⁻¹ * viol S (translate S (word D) x) y - η := by
  rw [miss_eq, Fintype.card_fin]
end

/-! ### Max-3-XOR -/

/-- For every factor below two, Max-3-XOR on one fixed system of equations per size. Only the
right-hand sides vary. -/
theorem xor_bounds {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSDP 1 (sat S) (fun b => α * opt S b) (opt S) ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcLP 1 (sat S) (fun b => α * opt S b) (opt S) := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 3/4 - 1/(2*α) with hδdef
  have hδ : δ < 1/2 := by
    have : 1/4 < 1/(2*α) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hη : 0 < 1 - α*(1-δ) := by
    have : α*(1-δ) = α/4 + 1/2 := by rw [hδdef]; field_simp; ring
    linarith
  obtain ⟨L,c,hL,hc,N₀,h⟩ := engine hδ hη
  refine ⟨L,c,hL,hc,N₀,fun n hn => ?_⟩
  obtain ⟨S,D,hS,hpos,hfar,hdist,hrank⟩ := h n hn
  refine ⟨S,hS,?_⟩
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

/-! ### Max-3-SAT on the clauses of the scopes -/

/-- For every factor below `8/7`, Max-3-SAT with zero-one weights on the `8m` clauses of the
scopes of one fixed system. The hard instances have exactly `4m` clauses. -/
theorem sat_bounds {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 8/7) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        Fintype.card (Pattern S) = 8*(L*n) ∧ (∀ b, (reject S b).card = 4*(L*n)) ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤
          fcSDP 1 (clauses S) (fun W => α * clauseOpt S W) (clauseOpt S) ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤
          fcLP 1 (clauses S) (fun W => α * clauseOpt S W) (clauseOpt S) := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 9/4 - 2/α with hδdef
  have hδ : δ < 1/2 := by
    have : 7/4 < 2/α := by rw [lt_div_iff₀ ha]; linarith
    linarith
  have hη : 0 < 4 - α*(4-δ) := by
    have : α*(4-δ) = 7*α/4 + 2 := by rw [hδdef]; field_simp; ring
    linarith
  obtain ⟨L,c,hL,hc,N₀,h⟩ := engine hδ hη
  refine ⟨L,c,hL,hc,N₀,fun n hn => ?_⟩
  obtain ⟨S,D,hS,hpos,hfar,hdist,hrank⟩ := h n hn
  have hcard : ∀ b, (reject S b).card = 4*(L*n) := fun b => by
    rw [card_reject hS.triple, Fintype.card_fin]
  refine ⟨S,hS,by rw [card_patterns hS.triple, Fintype.card_fin],hcard,?_⟩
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

/-! ### Stable set and vertex cover on the conflict graph -/

section
variable {L n : ℕ} {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))}

lemma independent_far (hd : Distance S (word D) D.card) (x : Cube (Fin (3*n)))
    {J : Finset (Pattern S)} (hJ : IsIndependentSet (conflict S) J) :
    ((J ∩ accept S (translate S (word D) x)).card : ℝ) ≤ ((L*n : ℕ) : ℝ) - D.card := by
  obtain ⟨y, hy⟩ := dominated S hJ
  have hc : (J ∩ accept S (translate S (word D) x)).card ≤
      (code S y ∩ accept S (translate S (word D) x)).card :=
    card_le_card (inter_subset_inter_right hy)
  have hc' : ((J ∩ accept S (translate S (word D) x)).card : ℝ) ≤
      (code S y ∩ accept S (translate S (word D) x)).card := by exact_mod_cast hc
  rw [code_accept] at hc'
  exact hc'.trans (sat_far hd x y)
end

/-- For every factor below two, maximum-weight stable set with zero-one weights on the conflict
graph of one fixed system. The graph has `8m` vertices and bounded degree. -/
theorem stable_bounds {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        Fintype.card (Pattern S) = 8*(L*n) ∧ Stable.Bounded (conflict S) (8 + 24*L) ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ Stable.fcSD (conflict S) α ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcIndependentSet (conflict S) α := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 3/4 - 1/(2*α) with hδdef
  have hδ : δ < 1/2 := by
    have : 1/4 < 1/(2*α) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hη : 0 < 1 - α*(1-δ) := by
    have : α*(1-δ) = α/4 + 1/2 := by rw [hδdef]; field_simp; ring
    linarith
  obtain ⟨L,c,hL,hc,N₀,h⟩ := engine hδ hη
  refine ⟨L,c,hL,hc,N₀,fun n hn => ?_⟩
  obtain ⟨S,D,hS,hpos,hfar,hdist,hrank⟩ := h n hn
  refine ⟨S,hS,by rw [card_patterns hS.triple, Fintype.card_fin],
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

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- The cost of a vertex cover on the weight set `W`. -/
def coverValue (W : Finset V) (U : {U : Finset V // IsVertexCover G U}) : ℝ := (U.1 ∩ W).card

def coverTable (a : ℝ) : Matrix (Finset V) {U : Finset V // IsVertexCover G U} ℝ :=
  fun W U => coverValue G W U - vertexCoverOpt G W / a

/-- The real SDP counterpart of `fcVertexCover`. -/
def fcSDCover (a : ℝ) :=
  fcSDP (-1) (coverValue G) (fun W => vertexCoverOpt G W / a) (vertexCoverOpt G)

lemma coverCertificates (a : ℝ) :
    sdpRank (coverTable G a) ≤ fcSDCover G a ∧ fcSDCover G a ≤ fcVertexCover G a := by
  let C := fun W => vertexCoverOpt G W / a
  let M := problemSlack (-1) (coverValue G) C (vertexCoverOpt G)
  have all (W) : IsSoundInstance (-1) (coverValue G) (vertexCoverOpt G) W := fun U => by
    have := vertexCoverOpt_le G W U
    simp only [coverValue]; linarith
  have he : coverTable G a = M.submatrix (fun W => ⟨W, all W⟩) id := by
    ext W U; simp only [coverTable, M, problemSlack, Matrix.submatrix_apply, id, C]; ring
  unfold fcSDCover fcVertexCover
  rw [Proof.fcSDP_eq (by norm_num), Proof.fcLP_eq (by norm_num), he]
  exact ⟨Proof.sdpRank_submatrix_le M _ _, Proof.sdpRank_le_lpRank M⟩
end

/-- For every factor below `7/6`, minimum-weight vertex cover with zero-one weights on the
conflict graph of one fixed system. -/
theorem cover_bounds {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 7/6) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        Fintype.card (Pattern S) = 8*(L*n) ∧ Stable.Bounded (conflict S) (8 + 24*L) ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSDCover (conflict S) α ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcVertexCover (conflict S) α := by
  have ha : 0 < α := by linarith
  set δ : ℝ := 3*α/2 - 5/4 with hδdef
  have hδ : δ < 1/2 := by rw [hδdef]; linarith
  have hη : 0 < (3+δ)/α - 3 := by
    rw [sub_pos, lt_div_iff₀ ha, hδdef]; linarith
  obtain ⟨L,c,hL,hc,N₀,h⟩ := engine hδ hη
  refine ⟨L,c,hL,hc,N₀,fun n hn => ?_⟩
  obtain ⟨S,D,hS,hpos,hfar,hdist,hrank⟩ := h n hn
  refine ⟨S,hS,by rw [card_patterns hS.triple, Fintype.card_fin],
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

end CSP
