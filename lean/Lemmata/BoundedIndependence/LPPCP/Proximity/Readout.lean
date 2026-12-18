module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Iteration

/-! Attach the external word only at the end. In addition to six proof bits a
tape reads one word bit; on marked occurrences it must agree with slot zero. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near
variable {M : ℕ}

namespace Marked
variable (S : Marked M)

abbrev p := Fintype.card S.X
abbrev r := Fintype.card S.E

def unpack (π : Cube S.p) : S.X → Bool := π ∘ Fintype.equivFin S.X

def testAt (j : S.E → Fin M) (e : S.E) : LocalTest M S.p 7 := by
  classical
  exact ⟨Fin.cons (.inl (j e)) (fun k : Fin 6 => .inr (Fintype.equivFin S.X (S.T.query e k))),
    fun x => S.T.accepts e (Fin.tail x) &&
      decide (S.T.query e 0 = S.pin (j e) → x 0 = Fin.tail x 0)⟩

lemma local_iff (j : S.E → Fin M) (e : S.E) (z : Cube M) (π : Cube S.p) :
    (S.testAt j e).reject z π = false ↔
    S.T.accepts e (response S.T (S.unpack π) e) = true ∧
      (S.T.query e 0 = S.pin (j e) → z (j e) = S.unpack π (S.T.query e 0)) := by
  have h : Fin.tail ((S.testAt j e).bits z π) = response S.T (S.unpack π) e := by
    funext k; simp [testAt,Fin.tail,LocalTest.bits,response,unpack]
  have h₀ : (S.testAt j e).bits z π 0 = z (j e) := rfl
  simp only [LocalTest.reject,show ∀ b : Bool, (!b) = false ↔ b = true by simp]
  let x := (S.testAt j e).bits z π
  classical
  change (S.T.accepts e (Fin.tail x) && decide (S.T.query e 0 = S.pin (j e) → x 0 = Fin.tail x 0)) = true ↔ _
  unfold x; rw [h,h₀,Bool.and_eq_true,decide_eq_true_eq]; rfl

lemma avg_count (T : S.E → LocalTest M S.p 7) (z : Cube M) (π : Cube S.p) :
    localRejection (T ∘ (Fintype.equivFin S.E).symm) z π =
      ((univ.filter fun e => (T e).reject z π = true).card : ℝ) / S.r := by
  unfold localRejection
  congr 1
  refine (Fintype.sum_equiv (Fintype.equivFin S.E).symm _ (fun e => val ((T e).reject z π))
    (fun _ => rfl)).trans ?_
  simp [val]

lemma readout (hm : 0 < M) : ∃ T : Fin S.r → LocalTest M S.p 7,
    (∀ a, Good S.T a → ∃ π, ∀ i, (T i).reject (S.word a) π = false) ∧
    ∀ z π, err S.T (S.unpack π) ≤ localRejection T z π ∧
      dist z (S.word (S.unpack π)) / M ≤ 20 * localRejection T z π := by
  classical
  let j := Function.extend S.tag (fun i => i.1) (fun _ => (⟨0,hm⟩ : Fin M))
  have hj (i : Tags M S.k) : j (S.tag i) = i.1 := S.tag.injective.extend_apply _ _ _
  let T := S.testAt j
  refine ⟨T ∘ (Fintype.equivFin S.E).symm,?_,?_⟩
  · intro a ha
    let π : Cube S.p := a ∘ (Fintype.equivFin S.X).symm
    have he : S.unpack π = a := by funext x; simp [unpack,π]
    refine ⟨π,fun i => ?_⟩
    apply (S.local_iff j _ _ π).mpr
    rw [he]; exact ⟨ha _,fun h => by rw [h]; rfl⟩
  intro z π
  rw [S.avg_count]
  let a := S.unpack π
  let B := univ.filter (fun e => (T e).reject z π = true)
  have hbad (e) (h : e ∉ B) := (S.local_iff j e z π).mp (by simpa [B,T] using h)
  constructor
  · have hs : rejectedEvents S.T a ⊆ B := by
      intro e he; by_contra hb
      exact Bool.false_ne_true ((mem_filter.mp he).2.symm.trans (hbad e hb).1)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  have hl : diff z (S.word a) * S.k ≤ B.card := by
    rw [← Fintype.card_fin S.k,← diff_prod]
    apply card_le_card_of_injOn S.tag _ S.tag.injective.injOn
    intro i hi; by_contra h
    have he := (hbad (S.tag i) h).2
    rw [hj,S.marked] at he
    exact (mem_filter.mp hi).2 (he rfl)
  rw [dist_diff,← mul_div_assoc]
  have hr := hm.trans_le S.enough
  apply (div_le_div_iff₀ (by positivity : (0:ℝ) < M) (by exact_mod_cast hr : (0:ℝ) < S.r)).mpr
  have hn : diff z (S.word a) * S.r ≤ 20 * B.card * M := by
    apply le_trans (Nat.mul_le_mul_left _ S.density)
    nlinarith only [Nat.mul_le_mul_right M hl]
  exact_mod_cast hn
end Marked

/-- A nonuniform PCPP theorem for arbitrary six-local existential presentations.
For nonempty relations the same verifier works at every proximity parameter:
rejection is at least an absolute constant times relative distance. -/
theorem presentation_pcpp : ∃ (d : ℕ) (C : ℝ), 0 < C ∧
    ∀ {M : ℕ}, 0 < M → ∀ (P : Cube M → Prop) (S : Marked M), (∃ z, P z) → S.Describes P →
    ∃ (p R : ℕ) (T : Fin R → LocalTest M p 7), 0 < R ∧ p+R ≤ (2*S.size)^d ∧
      (∀ z, P z → ∃ π, ∀ i, (T i).reject z π = false) ∧
      ∀ z π, ∃ y, P y ∧ dist z y / M ≤ C * localRejection T z π := by
  obtain ⟨d,B,c,hB,hc,h⟩ := stable
  refine ⟨d,20+B+1/c,by positivity,?_⟩
  intro M hm P S hne hS
  obtain ⟨R,hs,he,hd⟩ := h hm P S hS
  obtain ⟨T,ht,ht'⟩ := R.readout hm
  refine ⟨R.p,R.r,T,hm.trans_le R.enough,by rw [add_comm]; exact hs,?_,?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := he z hz
    exact ht b hb
  intro z π
  obtain ⟨her,hw⟩ := ht' z π
  have hn := (err_nn _ _).trans her
  rcases lt_or_ge (err R.T (R.unpack π)) c with hl|hl
  · obtain ⟨y,hy,hy'⟩ := hd _ hl
    refine ⟨y,hy,?_⟩
    have htri := div_le_div_of_nonneg_right (dist_triangle z (R.word (R.unpack π)) y)
      (by positivity : (0:ℝ) ≤ M)
    rw [add_div] at htri
    linarith only [htri,hw,hy',mul_le_mul_of_nonneg_left her hB.le,
      mul_nonneg (by positivity : 0 ≤ 1/c) hn]
  · obtain ⟨y,hy⟩ := hne
    refine ⟨y,hy,((div_le_one (by positivity : (0:ℝ) < M)).mpr (dist_le z y)).trans ?_⟩
    have ht₀ := mul_le_mul_of_nonneg_left (hl.trans her) (by positivity : 0 ≤ 1/c)
    rw [one_div,inv_mul_cancel₀ hc.ne'] at ht₀
    rw [one_div]; nlinarith only [ht₀,mul_nonneg (by positivity : 0 ≤ 20+B) hn]
end LPPCP.Near
