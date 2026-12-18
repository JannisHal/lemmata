module

public import Lemmata.PerfectComm.Paper.Det.Sweep
public import Lemmata.PerfectComm.Deterministic.Scale

@[expose] public section

/-! A single empirical measure for all possible arrays of public
neighborhoods in *both* orientations. The same draws are used for both
perfect-graph colorings. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm.Multi (slots)
open Lemmata.PerfectComm (Perfect)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {l : Logbook α} {S Y : Finset α}
  {m : ℕ} {a : Plan} {μ ν : α → ℝ} {q : ℝ} {R : α → Finset ℕ}

structure Valid (a : Plan) (n : ℕ) : Prop where
  slot : a.cfg.Valid
  k : 1 ≤ a.cfg.k
  many : 0 < a.M
  step : 0 < a.ρ
  low : a.ρ ≤ 1/2
  sparse : 0 ≤ a.p
  allowed : a.M * (4*a.cfg.m*a.p) ≤ a.ρ
  log : Real.log ((2:ℝ)*(n+1)^((4*a.cfg.m+10)*(2*a.cfg.m))) < a.M*a.ρ^2
  pos : 0 < a.q
  disc : a.q ≤ 1
  rate : ∃ r : ℝ, 0 ≤ r ∧ (2*a.cfg.m:ℝ)*r ≤ 1/17 ∧ 10*a.cfg.θ ≤ a.q*r

abbrev Names (α : Type) [Fintype α] (m : ℕ) := ↥(choices (univ : Finset α) (4*m+10))
abbrev Code (α : Type) [Fintype α] (m : ℕ) := Fin (2*m) → Names α m

theorem count (α : Type) [Fintype α] (m : ℕ) :
    Fintype.card (Bool × Code α m) ≤ 2*(Fintype.card α+1)^((4*m+10)*(2*m)) := by
  rw [Fintype.card_prod,Fintype.card_bool]
  apply Nat.mul_le_mul_left
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul (Fintype.card α+1)]
  exact Nat.pow_le_pow_left (by simpa using choices_size (univ : Finset α) (4*m+10)) _

theorem log_bound (v : Valid a (Fintype.card α)) :
    Real.log (Fintype.card (Bool × Code α a.cfg.m)) < a.M*a.ρ^2 := by
  have nm : Nonempty (Names α a.cfg.m) := ⟨⟨∅,mem_choices.mpr ⟨empty_subset _,by simp⟩⟩⟩
  have pos : 0 < (Fintype.card (Bool × Code α a.cfg.m) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply lt_of_le_of_lt (Real.log_le_log pos _) v.log
  exact_mod_cast count α a.cfg.m

def base (Y : Finset α) := mask Y (fun _ => (1:ℝ))

omit [Fintype α] in
lemma base_unit (Y : Finset α) : Tests.UnitWeight (base Y) :=
  mask_unit Y (fun _ => ⟨zero_le_one,le_rfl⟩)

def guaranteed (G : SimpleGraph α) (l : Logbook α) (h : History α m) (x : α) :=
  min (need l x) (left G l h (2*m) x).card

def phi (G : SimpleGraph α) (Y : Finset α) (l : Logbook α) (q : ℝ)
    (h : History α m) (x : α) := base Y x * q ^ guaranteed G l h x

def tests (G : SimpleGraph α) (Y : Finset α) (l : Logbook α) (q : ℝ)
    (m : ℕ) (u : Code α m) := phi G Y l q (fun i => (u i).val)

omit [Fintype α] in
lemma start (len : ∀ f, slots f l ≤ 2*m) (G : SimpleGraph α) (Y : Finset α) (q : ℝ) :
    phi G Y l q (fun _ : Fin (2*m) => ∅) = fun x => base Y x * q ^ need l x := by
  funext x
  have eq : blocked G (fun _ : Fin (2*m) => ∅) (2*m) x = ∅ := by
    ext; simp [blocked,entry]
  simp only [phi,guaranteed,left,eq,sdiff_empty,colors_size,min_eq_left (need_le len x)]

structure Sampled (a : Plan) (G : SimpleGraph α) (Y : Finset α) (l : Logbook α)
    (μ ν : α → ℝ) (R : α → Finset ℕ) : Prop where
  prob : Prob ν
  stable : ∀ j < 2*a.cfg.m, (color G (who a.cfg.m j))ᶜ.IsClique (Sweep.members R j : Set α)
  valid : ∀ x, R x ⊆ palette l a.cfg.m x
  exactSize : ∀ x, ν x ≠ 0 → (R x).card = need l x
  accurate : ∀ h : History α a.cfg.m, (∀ j < 2*a.cfg.m, (entry h j).card ≤ 4*a.cfg.m+10) →
    |mean ν (phi G Y l a.q h) - mean μ (phi G Y l a.q h)| ≤ 4*a.ρ

variable [StabGen.Labels α] [Nonempty α]

def prepare (a : Plan) (G : SimpleGraph α) (Y : Finset α) (l : Logbook α) (μ : α → ℝ) :=
  let T := tests G Y l a.q a.cfg.m
  let B := Marked.avoid G l
  let S := Sample.points μ B a.ρ a.M T
  let ν := Sample.measure μ B a.ρ a.M T
  (ν,assign G l a.cfg.m S)

theorem prepare_ok (v : Valid a (Fintype.card α)) (pg : Perfect G) (pr : Prob μ)
    (log : Logged G μ a.p l) (len : ∀ f, slots f l ≤ 2*a.cfg.m) (Y : Finset α) :
    let data := prepare a G Y l μ
    Sampled a G Y l μ data.1 data.2 := by
  let T := tests G Y l a.q a.cfg.m
  let B := Marked.avoid G l
  let S := Sample.points μ B a.ρ a.M T
  let ν := Sample.measure μ B a.ρ a.M T
  have set := Marked.settings_of_bound (a:=a) pr v.step v.low v.sparse v.allowed log len
  have clear : Clear G l S := Marked.clear (set.clear (Sample.signed μ T))
  refine ⟨Sample.prob v.many,fun _ hj => assigned_stable pg clear len hj,
    assigned_subset G l _ S,?_,?_⟩
  · intro x px
    have xs : x ∈ S := by_contra (fun bad => px (Sample.off bad))
    exact assigned_size pg clear len x xs
  · intro h size
    have small (i : Fin (2*a.cfg.m)) : (h i).card ≤ 4*a.cfg.m+10 := by
      simpa only [entry,dite_eq_left i.isLt] using size i i.isLt
    let u : Code α a.cfg.m :=
      fun i => ⟨h i,mem_choices.mpr ⟨subset_univ _,small i⟩⟩
    exact set.accurate (f:=T) v.many (log_bound v)
      (fun _ x => Tests.term (base_unit Y) v.pos v.disc x _) u

end Lemmata.PerfectComm.Paper.Det
