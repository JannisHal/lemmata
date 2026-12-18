module

public import Lemmata.BoundedIndependence.HighRate.Grid
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Minor.Order
public import Mathlib.Algebra.Field.ZMod
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Representability (the remarks at the end of Appendix D).** For matroids given by centers
of size `m` with a common cap `r = m - d` (the systems of `FixedHost.SplitMatroid`):

* the restriction to a center is uniform of rank `r`;
* contracting `r - 2` elements of a center leaves a uniform matroid of rank two on `d + 2`
  elements, so for `d ≥ 2` there is a `U_{2,4}` minor;
* the matroid is not representable over a field with at most `d` elements, in particular not
  binary for `d ≥ 2`, hence not regular;
* for `d ≥ 2` a set of `r + 1` elements of a center is a circuit smaller than a basis, so the
  matroid is not paving.

The non-representability is proved directly: in a representation, the vectors of `d` elements
of a center lie, modulo the span of `r - 2` further elements, in a plane spanned by two of them,
and they have pairwise distinct nonzero ratios of coordinates. -/
noncomputable section
open Finset
open FixedHost.Rank.SplitMatroid
open scoped Matroid
namespace HighRate

/-- A matroid is **representable** over the field `F` if there are vectors `v e` in an
`F`-vector space such that a subset of the ground set is independent iff its vectors are
linearly independent. -/
def IsRepresentable {α : Type} (M : Matroid α) (F : Type) [Field F] : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W) (v : α → W),
    ∀ I ⊆ M.E, (M.Indep I ↔ LinearIndepOn F v I)

/-- A matroid is **paving** if no circuit is smaller than a basis. -/
def IsPaving {α : Type} (M : Matroid α) : Prop :=
  ∀ C B, M.IsCircuit C → M.IsBase B → B.ncard ≤ C.ncard

section Linear
variable {E F W : Type} [Field F] [AddCommGroup W] [Module F W] {v : E → W}

lemma mem_span_pair {e f : E} {S : Set E} {y : W}
    (hy : y ∈ Submodule.span F (v '' insert e (insert f S))) :
    ∃ a b : F, ∃ w ∈ Submodule.span F (v '' S), y = a • v e + b • v f + w := by
  rw [Set.image_insert_eq, Set.image_insert_eq, Submodule.span_insert,
    Submodule.span_insert] at hy
  obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy1
  obtain ⟨y3, hy3, w, hw, rfl⟩ := Submodule.mem_sup.1 hy2
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy3
  exact ⟨a, b, w, hw, by abel⟩

lemma smul_add_mem_span {f : E} {S : Set E} (b : F) {w : W}
    (hw : w ∈ Submodule.span F (v '' S)) :
    b • v f + w ∈ Submodule.span F (v '' insert f S) := by
  rw [Set.image_insert_eq, Submodule.span_insert]
  exact Submodule.add_mem_sup (Submodule.mem_span_singleton.2 ⟨b, rfl⟩) hw

end Linear

namespace Rules
variable {E X : Type} [DecidableEq E] [Fintype E] (G : Rules E X) (hB : ∃ B, G.Base B)

/-- Independence in the realized matroid is independence for the caps. -/
lemma realize_indep_iff (I : Finset E) : (G.realize hB).Indep ↑I ↔ G.Indep I := by
  constructor
  · intro h
    obtain ⟨B, hB', hIB⟩ := h.exists_isBase_superset
    obtain ⟨B', hb, rfl⟩ := (show G.BaseSet B from hB')
    exact hb.indep.sub (Finset.coe_subset.1 hIB)
  · intro h
    obtain ⟨B, hb, hIB⟩ := G.full h hB
    exact ((G.isBase hB B).2 hb).indep.subset (Finset.coe_subset.2 hIB)

variable {G} {r : ℕ} (hcap : ∀ x, G.cap x = r) (hcard : ∀ x, (G.flat x).card = G.rank)
  (hr : r ≤ G.rank)
include hcap hr

/-- **The restriction to a center is uniform of rank `r`.** -/
lemma flat_indep_iff (x : X) {J : Finset E} (hJ : J ⊆ G.flat x) :
    (G.realize hB).Indep ↑J ↔ J.card ≤ r := by
  rw [realize_indep_iff]
  constructor
  · intro h
    have := h.2 x
    rwa [inter_eq_left.2 hJ, hcap] at this
  · intro h
    refine ⟨h.trans hr, fun x' => ?_⟩
    rw [hcap]
    by_cases hx : x' = x
    · subst hx; rw [inter_eq_left.2 hJ]; exact h
    · have hs := G.separate x x' (Ne.symm hx)
      rw [hcap, hcap] at hs
      have : (J ∩ G.flat x').card ≤ (G.flat x ∩ G.flat x').card :=
        card_le_card (inter_subset_inter hJ (Subset.refl _))
      omega

include hcard

/-- **Uniform minors of rank two.** Contracting `r - 2` elements of a center and deleting all
elements outside the center leaves the uniform matroid of rank two on the remaining
`rank - r + 2` elements; restricting further gives every smaller size, so for `rank ≥ r + 2`
there is a `U_{2,4}` minor. -/
theorem uniform_minor (x : X) (h2 : 2 ≤ r) {n : ℕ} (hn : n ≤ G.rank - r + 2) :
    ∃ N : Matroid E, N ≤m G.realize hB ∧ N.E.ncard = n ∧
      ∀ J ⊆ N.E, (N.Indep J ↔ J.ncard ≤ 2) := by
  set A := G.flat x
  obtain ⟨S, hSA, hS⟩ := exists_subset_card_eq (s := A) (n := r - 2)
    (by rw [hcard]; omega)
  have hAS : (A \ S).card = G.rank - r + 2 := by
    rw [card_sdiff_of_subset hSA, hcard]; omega
  obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq (s := A \ S) (n := n) (by omega)
  set M := G.realize hB
  have hSi : M.Indep ↑S := (flat_indep_iff hB hcap hr x hSA).2 (by omega)
  refine ⟨M ／ (↑S : Set E) ＼ ((Set.univ \ ↑S) \ ↑T), Matroid.contract_delete_isMinor _ _ _, ?_, ?_⟩
  · have hE : (M ／ (↑S : Set E) ＼ ((Set.univ \ ↑S) \ ↑T)).E = ↑T := by
      rw [Matroid.delete_ground, Matroid.contract_ground, Rules.whole]
      ext a
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, not_and, not_not]
      constructor
      · rintro ⟨ha, h⟩; exact h ha
      · intro ha
        exact ⟨fun hs => (mem_sdiff.1 (hTA ha)).2 hs, fun _ => ha⟩
    rw [hE, Set.ncard_coe_finset, hT]
  · intro J hJ
    have hJT : J ⊆ ↑T := by
      intro a ha
      have := hJ ha
      rw [Matroid.delete_ground, Matroid.contract_ground, Rules.whole] at this
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, not_and, not_not] at this
      exact this.2 this.1
    have hJfin : J.Finite := (T.finite_toSet).subset hJT
    obtain ⟨J', rfl⟩ : ∃ J' : Finset E, ↑J' = J := ⟨hJfin.toFinset, by simp⟩
    have hJ'T : J' ⊆ T := Finset.coe_subset.1 hJT
    have hdisj : Disjoint J' S := by
      rw [Finset.disjoint_left]
      intro a ha hs
      exact (mem_sdiff.1 (hTA (hJ'T ha))).2 hs
    rw [Matroid.delete_indep_iff, hSi.contract_indep_iff, Set.ncard_coe_finset]
    have hunion : ((↑J' : Set E) ∪ ↑S) = ↑(J' ∪ S) := by simp
    have hsub : J' ∪ S ⊆ A := union_subset (fun a ha => (mem_sdiff.1 (hTA (hJ'T ha))).1) hSA
    rw [hunion, flat_indep_iff hB hcap hr x hsub, card_union_of_disjoint hdisj, hS]
    constructor
    · rintro ⟨⟨-, h⟩, -⟩; omega
    · intro h
      refine ⟨⟨Finset.disjoint_coe.2 hdisj, by omega⟩, ?_⟩
      rw [Set.disjoint_left]
      intro a ha h'
      exact h'.2 (Finset.mem_coe.2 (hJ'T ha))

/-- **Not representable over small fields.** If the cap is at least two, the matroid is not
representable over any field with at most `rank - r` elements. -/
theorem not_representable (x : X) (h2 : 2 ≤ r) (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F ≤ G.rank - r) : ¬ IsRepresentable (G.realize hB) F := by
  classical
  rintro ⟨W, _, _, v, hv⟩
  set A := G.flat x
  have hind : ∀ J : Finset E, J ⊆ A → (LinearIndepOn F v (↑J : Set E) ↔ J.card ≤ r) := by
    intro J hJ
    rw [← hv _ (by simp [Rules.whole]), flat_indep_iff hB hcap hr x hJ]
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨S, hSA, hS⟩ := exists_subset_card_eq (s := A) (n := r - 2) (by rw [hcard]; omega)
  set T := A \ S with hTdef
  have hTc : T.card = G.rank - r + 2 := by rw [card_sdiff_of_subset hSA, hcard]; omega
  obtain ⟨e, he⟩ : T.Nonempty := card_pos.1 (by omega)
  obtain ⟨f, hf⟩ : (T.erase e).Nonempty := card_pos.1 (by rw [card_erase_of_mem he]; omega)
  have hfe : f ≠ e := ne_of_mem_erase hf
  have hfT : f ∈ T := mem_of_mem_erase hf
  set T' := (T.erase e).erase f with hT'def
  have hT'c : T'.card = G.rank - r := by
    rw [card_erase_of_mem hf, card_erase_of_mem he, hTc]; omega
  have memT : ∀ {a}, a ∈ T → a ∈ A ∧ a ∉ S := fun ha => mem_sdiff.1 ha
  -- independence of small sets inside the center
  have indep_of : ∀ J : Finset E, J ⊆ A → J.card ≤ r → LinearIndepOn F v (↑J : Set E) :=
    fun J hJ hc => (hind J hJ).2 hc
  have notin_span : ∀ (a : E) (J : Finset E), J ⊆ A → a ∈ A → a ∉ J → J.card + 1 ≤ r →
      v a ∉ Submodule.span F (v '' (↑J : Set E)) := by
    intro a J hJ ha haJ hc
    have hi := indep_of (insert a J) (insert_subset ha hJ) (by rw [card_insert_of_notMem haJ]; omega)
    rw [Finset.coe_insert, linearIndepOn_insert (by simpa using haJ)] at hi
    exact hi.2
  -- every element of `T'` lies in the span of `S ∪ {e, f}`
  have hspan : ∀ t ∈ T', ∃ a b : F, ∃ w ∈ Submodule.span F (v '' (↑S : Set E)),
      v t = a • v e + b • v f + w := by
    intro t ht
    have htf : t ≠ f := ne_of_mem_erase ht
    have hte : t ≠ e := ne_of_mem_erase (mem_of_mem_erase ht)
    have htT : t ∈ T := mem_of_mem_erase (mem_of_mem_erase ht)
    set B := insert e (insert f S)
    have hBA : B ⊆ A := insert_subset (memT he).1 (insert_subset (memT hfT).1 hSA)
    have hfS : f ∉ S := (memT hfT).2
    have heB : e ∉ insert f S := by
      simp only [mem_insert, not_or]; exact ⟨Ne.symm hfe, (memT he).2⟩
    have hBc : B.card = r := by
      rw [card_insert_of_notMem heB, card_insert_of_notMem hfS, hS]; omega
    have htB : t ∉ B := by
      simp only [B, mem_insert, not_or]; exact ⟨hte, htf, (memT htT).2⟩
    have hdep : ¬ LinearIndepOn F v (↑(insert t B) : Set E) := by
      rw [hind _ (insert_subset (memT htT).1 hBA), card_insert_of_notMem htB, hBc]; omega
    have hBi : LinearIndepOn F v (↑B : Set E) := indep_of B hBA hBc.le
    rw [Finset.coe_insert, linearIndepOn_insert (by simpa using htB)] at hdep
    have hmem : v t ∈ Submodule.span F (v '' (↑B : Set E)) := by
      by_contra h; exact hdep ⟨hBi, h⟩
    simp only [B, Finset.coe_insert] at hmem
    exact mem_span_pair hmem
  choose a b w hw hvt using hspan
  -- the coefficients are nonzero
  have ha0 : ∀ t (ht : t ∈ T'), a t ht ≠ 0 := by
    intro t ht h0
    have htT : t ∈ T := mem_of_mem_erase (mem_of_mem_erase ht)
    have htf : t ≠ f := ne_of_mem_erase ht
    have hmem : v t ∈ Submodule.span F (v '' (↑(insert f S) : Set E)) := by
      rw [hvt t ht, h0, zero_smul, zero_add, Finset.coe_insert]
      exact smul_add_mem_span _ (hw t ht)
    refine notin_span t (insert f S) (insert_subset (memT hfT).1 hSA) (memT htT).1 ?_ ?_ hmem
    · simp only [mem_insert, not_or]; exact ⟨htf, (memT htT).2⟩
    · rw [card_insert_of_notMem (memT hfT).2, hS]; omega
  have hb0 : ∀ t (ht : t ∈ T'), b t ht ≠ 0 := by
    intro t ht h0
    have htT : t ∈ T := mem_of_mem_erase (mem_of_mem_erase ht)
    have hte : t ≠ e := ne_of_mem_erase (mem_of_mem_erase ht)
    have hmem : v t ∈ Submodule.span F (v '' (↑(insert e S) : Set E)) := by
      rw [hvt t ht, h0, zero_smul, add_zero, Finset.coe_insert]
      exact smul_add_mem_span _ (hw t ht)
    refine notin_span t (insert e S) (insert_subset (memT he).1 hSA) (memT htT).1 ?_ ?_ hmem
    · simp only [mem_insert, not_or]; exact ⟨hte, (memT htT).2⟩
    · rw [card_insert_of_notMem (memT he).2, hS]; omega
  -- the ratios are distinct and nonzero
  let c : E → F := fun t => if ht : t ∈ T' then a t ht / b t ht else 0
  have hct : ∀ t (ht : t ∈ T'), c t = a t ht / b t ht := fun t ht => by simp [c, ht]
  have hc0 : ∀ t ∈ T', c t ∈ (univ : Finset F).erase 0 := by
    intro t ht
    rw [hct t ht, mem_erase]
    exact ⟨div_ne_zero (ha0 t ht) (hb0 t ht), mem_univ _⟩
  have hinj : Set.InjOn c ↑T' := by
    intro t ht s hs hts
    by_contra hne
    rw [Finset.mem_coe] at ht hs
    rw [hct t ht, hct s hs] at hts
    have hbt := hb0 t ht
    have hbs := hb0 s hs
    have hcross : b s hs * a t ht = b t ht * a s hs := by
      rw [div_eq_div_iff hbt hbs] at hts; linear_combination hts
    have hsT : s ∈ T := mem_of_mem_erase (mem_of_mem_erase hs)
    have htT : t ∈ T := mem_of_mem_erase (mem_of_mem_erase ht)
    have hmem : v t ∈ Submodule.span F (v '' (↑(insert s S) : Set E)) := by
      have hkey : v t = (b s hs)⁻¹ • ((b t ht) • v s +
          ((b s hs) • w t ht - (b t ht) • w s hs)) := by
        rw [hvt s hs, hvt t ht]
        have hx : (b s hs)⁻¹ * (b s hs) = 1 := inv_mul_cancel₀ hbs
        have e1 : (b s hs)⁻¹ * (b t ht * a s hs) = a t ht := by
          rw [← hcross, ← mul_assoc, hx, one_mul]
        have e2 : (b s hs)⁻¹ * (b t ht * b s hs) = b t ht := by
          rw [mul_comm (b t ht), ← mul_assoc, hx, one_mul]
        simp only [smul_add, smul_sub, smul_smul, e1, e2, hx, one_smul]
        abel
      rw [hkey, Finset.coe_insert]
      refine Submodule.smul_mem _ _ (smul_add_mem_span _ ?_)
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hw t ht))
        (Submodule.smul_mem _ _ (hw s hs))
    refine notin_span t (insert s S) (insert_subset (memT hsT).1 hSA) (memT htT).1 ?_ ?_ hmem
    · simp only [mem_insert, not_or]; exact ⟨hne, (memT htT).2⟩
    · rw [card_insert_of_notMem (memT hsT).2, hS]; omega
  have hle := card_le_card_of_injOn c hc0 hinj
  rw [card_erase_of_mem (mem_univ _), card_univ, hT'c] at hle
  omega

/-- **Not binary, hence not regular.** -/
theorem not_binary (x : X) (h2 : 2 ≤ r) (hd : 2 ≤ G.rank - r) :
    ¬ IsRepresentable (G.realize hB) (ZMod 2) :=
  not_representable hB hcap hcard hr x h2 (ZMod 2) (by rw [ZMod.card]; exact hd)

theorem not_regular (x : X) (h2 : 2 ≤ r) (hd : 2 ≤ G.rank - r) :
    ¬ ∀ (F : Type) [Field F], IsRepresentable (G.realize hB) F :=
  fun h => not_binary hB hcap hcard hr x h2 hd (h (ZMod 2))

/-- **Not paving.** If `rank ≥ r + 2`, then `r + 1` elements of a center form a circuit that is
smaller than a basis. -/
theorem not_paving (x : X) (hd : 2 ≤ G.rank - r) : ¬ IsPaving (G.realize hB) := by
  intro hp
  obtain ⟨C, hCA, hC⟩ := exists_subset_card_eq (s := G.flat x) (n := r + 1)
    (by rw [hcard]; omega)
  have hcirc : (G.realize hB).IsCircuit ↑C := by
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun h => ?_, by simp [Rules.whole]⟩, fun a ha => ?_⟩
    · have := (flat_indep_iff hB hcap hr x hCA).1 h; omega
    · have hsub : C.erase a ⊆ G.flat x := (erase_subset _ _).trans hCA
      have he : (↑C : Set E) \ {a} = ↑(C.erase a) := by simp
      rw [he, flat_indep_iff hB hcap hr x hsub, card_erase_of_mem (by simpa using ha), hC]
      omega
  obtain ⟨B, hb⟩ := hB
  have := hp _ _ hcirc ((G.isBase _ B).2 hb)
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hb.1, hC] at this
  omega

end Rules

/-! ### The matroids of Appendix D -/

section Grid
variable {F : Type} [_root_.Field F] [Fintype F] {K L Q h : ℕ} (v : Fin K ≃ F) {k d : ℕ}
  {E : Type} [DecidableEq E] [Fintype E] {e : Fin K × Fin L × Fin Q ↪ E}
  {U : F → (Fin L → Fin Q)} {σ : FixedHost.Rank.Cube (Fin h) ≃ F} (hA : Admissible K h k d U)

lemma rules_cap (x : rs v k) : (rules v (e := e) (σ := σ) hA).cap x = K * L - d := rfl

lemma rules_card (x : rs v k) :
    ((rules v (e := e) (σ := σ) hA).flat x).card = (rules v (e := e) (σ := σ) hA).rank := by
  simp [rules, center]

/-- **Representability of the matroids of Appendix D.** For `d ≥ 2` and `d + 2 ≤ K L`: the
restriction to every center is uniform of rank `K L - d`; there is a `U_{2,4}` minor and a
uniform minor of rank two on `d + 2` elements; the matroid is not representable over any
field with at most `d` elements, not binary, not regular and not paving. -/
theorem matroid_representability (hd : 2 ≤ d) (hmd : d + 2 ≤ K * L) :
    (∀ (x : rs v k) (J : Finset E), J ⊆ center v (e := e) (U := U) (σ := σ) x →
      ((matroid v (e := e) (σ := σ) hA).Indep ↑J ↔ J.card ≤ K * L - d)) ∧
    (∃ N : Matroid E, N ≤m matroid v (e := e) (σ := σ) hA ∧ N.E.ncard = d + 2 ∧
      ∀ J ⊆ N.E, (N.Indep J ↔ J.ncard ≤ 2)) ∧
    (∃ N : Matroid E, N ≤m matroid v (e := e) (σ := σ) hA ∧ N.E.ncard = 4 ∧
      ∀ J ⊆ N.E, (N.Indep J ↔ J.ncard ≤ 2)) ∧
    (∀ (F' : Type) [Field F'] [Fintype F'], Fintype.card F' ≤ d →
      ¬ IsRepresentable (matroid v (e := e) (σ := σ) hA) F') ∧
    ¬ IsRepresentable (matroid v (e := e) (σ := σ) hA) (ZMod 2) ∧
    (¬ ∀ (F' : Type) [Field F'], IsRepresentable (matroid v (e := e) (σ := σ) hA) F') ∧
    ¬ IsPaving (matroid v (e := e) (σ := σ) hA) := by
  set G := rules v (e := e) (σ := σ) hA
  have hcap : ∀ x, G.cap x = K * L - d := rules_cap v hA
  have hcard : ∀ x, (G.flat x).card = G.rank := rules_card v hA
  have hrank : G.rank = K * L := rfl
  have hr : K * L - d ≤ G.rank := by rw [hrank]; omega
  have hB := exists_base v (e := e) (σ := σ) hA
  have x0 : rs v k := 0
  have h2 : 2 ≤ K * L - d := by omega
  have hdr : G.rank - (K * L - d) = d := by rw [hrank]; omega
  refine ⟨fun x J hJ => Rules.flat_indep_iff hB hcap hr x hJ, ?_, ?_, fun F' _ _ hq => ?_, ?_, ?_,
    ?_⟩
  · exact Rules.uniform_minor hB hcap hcard hr x0 h2 (by rw [hdr])
  · exact Rules.uniform_minor hB hcap hcard hr x0 h2 (by rw [hdr]; omega)
  · exact Rules.not_representable hB hcap hcard hr x0 h2 F' (by rw [hdr]; exact hq)
  · exact Rules.not_binary hB hcap hcard hr x0 h2 (by rw [hdr]; exact hd)
  · exact Rules.not_regular hB hcap hcard hr x0 h2 (by rw [hdr]; exact hd)
  · exact Rules.not_paving hB hcap hcard hr x0 (by rw [hdr]; exact hd)

end Grid

end HighRate
