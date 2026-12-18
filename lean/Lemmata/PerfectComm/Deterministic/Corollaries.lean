module

public import Lemmata.PerfectComm.Deterministic.Sharp.Exact
public import Lemmata.PerfectComm.Bridge

@[expose] public section

/-! The same public tree gives the numerical communication bound in the
manuscript's protocol interface. Its generated LP also gives a direct
bound in the archive's extension-complexity interface. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm Lemmata.PerfectComm.Weighted
open Lemmata.ExtendedFormulations Lemmata.XCLowerBounds

variable {α : Type} [Fintype α] {G : SimpleGraph α} {P : Promise α}
  {U : Finset α} {T : Tree α Unit} {m L : ℕ}

theorem terminal_protocol (cl : G.IsClique (U : Set α)) (ord : Fintype.card α ≤ 2^L)
    (legal : P ≤ game G) (inside : Inside P U) : Can P (L+2) := by
  apply ask_name (t:=0) false (fun x => x ∈ U) ord
  · apply Can.leaf True
    rintro K S ⟨hp,no⟩
    exact iff_true_intro (disjoint_left.mpr fun _ yk ys => no ⟨_,ys,inside K S hp _ yk ys⟩)
  · intro x xu
    apply Can.leaf True
    rintro K S ⟨hp,xs,miss⟩
    apply iff_true_intro
    apply disjoint_left.mpr
    intro y yk ys
    have ne : x ≠ y := by rintro rfl; exact miss yk
    exact (legal K S hp).2 xs ys ne (cl xu (inside K S hp y yk ys) ne)

/-- Choose an avoiding child using only the owner's private input.
Unused bit strings give vacuous promise problems. -/
theorem Checked.protocol {R : Finset α → Unit → Prop} (h : Checked G U m T R)
    (endCl : ∀ V z, R V z → G.IsClique (V : Set α)) (ord : Fintype.card α ≤ 2^L)
    (legal : P ≤ game G) (inside : Inside P U) : Can P (m+(L+2)) := by
  induction h generalizing P with
  | done ok =>
    exact (terminal_protocol (endCl _ _ ok) ord legal inside).pad (Nat.le_add_left ..)
  | @ask V R f k a b c D T _ len budget safe _ ih =>
    let label (i : Fin k) : Fin (2^a) := ⟨i.val,i.isLt.trans_le len⟩
    let msg (I : Finset α) : Fin (2^a) :=
      if h : ∃ i, Disjoint I (D i) then label h.choose else ⟨0,by positivity⟩
    have offer (K S : Finset α) (h : P K S) : ∃ i, Disjoint (side f K S) (D i) :=
      safe _ (fun _ hx _ hy ne => side_clique (legal K S h) f hx hy ne)
    apply Can.pad (a:=a+(b+(L+2))) _ (by omega)
    apply Can.ask f msg
    intro j
    by_cases valid : ∃ i, label i = j
    · obtain ⟨i,rfl⟩ := valid
      apply ih i endCl (fun K S h => legal K S h.1)
      rintro K S ⟨hp,sent⟩ y yk ys
      have ex := offer K S hp
      rw [show msg (side f K S) = label ex.choose from dite_eq_left ex] at sent
      have eq : ex.choose = i := Fin.ext (congrArg (fun v : Fin (2^a) => v.val) sent)
      have avoid : Disjoint (side f K S) (D i) := eq ▸ ex.choose_spec
      exact mem_sdiff.mpr ⟨inside K S hp y yk ys,
        disjoint_left.mp avoid (common_side yk ys f)⟩
    · apply vacuous
      rintro K S ⟨hp,sent⟩
      have ex := offer K S hp
      exact valid ⟨ex.choose,by simpa only [msg,dite_eq_left ex] using sent⟩

theorem Exact.xc_le [d : DecidableEq α] {Q : LP.System α} (h : Exact G Q m) :
    xc (stabPolytope G) ≤ ((2^m : ℕ) : ℕ∞) := by
  have e : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  subst d
  exact xc_le_iff.mpr (h.extension.hasExtension (r:=2^m) (by
    rw [Fintype.card_coe]
    exact h.inequalities))

/-- The coefficient 2^18 works for both the deterministic communication
bound and the exponent of the extension size. Includes the empty graph. -/
theorem numerical_bounds [DecidableEq α] (pg : Perfect G) :
    (let b := 2^18 * rowscale (Fintype.card α)
     Can (game G) b ∧ xc (stabPolytope G) ≤ ((2^b : ℕ) : ℕ∞)) := by
  let n := Fintype.card α
  let b := 2^18 * rowscale n
  have inside : Inside (game G) univ := fun _ _ _ _ _ _ => mem_univ _
  by_cases zero : n = 0
  · have comm : Can (game G) b := (inside_empty inside (by rw [card_univ]; exact zero)).pad
      (Nat.zero_le _)
    have bound := (extension_of_protocol pg comm).xc_le
    rw [show Fintype.card α = 0 from zero,zero_add] at bound
    exact ⟨comm,bound⟩
  let _ : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
  let _ : StabGen.Labels α :=
    ⟨fun x => Time.enc (Fintype.equivFin α x),Time.Codec.inj.comp (Fintype.equivFin α).injective⟩
  have tree := Sharp.checked pg
  have comm := tree.protocol (fun _ _ h => h) (below n).le le_rfl inside
  refine ⟨comm.pad ?_,(Sharp.precise pg).1.xc_le⟩
  have le : digits n ≤ rowscale n :=
    Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _) 2)
  have pos := digits_pos n
  change 241000 * rowscale n + (digits n + 2) ≤ 2^18 * rowscale n
  omega

/-- For n ≥ 2 the direct row bound also gives the power form of
the theorem, with an explicit exponent and no extra n inequalities. -/
theorem power_bound [DecidableEq α] (pg : Perfect G) (hn : 2 ≤ Fintype.card α) :
    let n := Fintype.card α
    let J := digits (digits n)
    xc (stabPolytope G) ≤ ((n^(2^19 * J^2) : ℕ) : ℕ∞) := by
  let n := Fintype.card α
  let J := digits (digits n)
  have hl := Nat.log_pos (by decide : 1 < 2) hn
  have double : digits n ≤ 2 * Nat.log 2 n := by unfold digits n; omega
  apply (numerical_bounds pg).2.trans
  apply ENat.natCast_le_natCast.mpr
  calc
    2^(2^18 * rowscale n) ≤ 2^(2^18 * (2 * Nat.log 2 n * J^2)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ double))
    _ = (2^Nat.log 2 n)^(2^19 * J^2) := by rw [← pow_mul]; congr 1; ring
    _ ≤ n^(2^19 * J^2) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by unfold n; omega)) _

end Lemmata.PerfectComm.StabGen
