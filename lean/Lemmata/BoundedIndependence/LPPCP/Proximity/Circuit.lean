module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Readout

/-! A circuit corollary of the same proof, independent of the parity application.
The circuit can have existentially quantified witness bits. Both witness and
intermediate gate values are hidden: distance is measured on the input only. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence
namespace LPPCP
namespace Near.Gates
variable {M w K : ℕ} (C : Circuit M w K)

abbrev Addr (M w K : ℕ) := Fin M ⊕ Fin w ⊕ Fin K
abbrev Events (M K : ℕ) := Option (Fin K) ⊕ Tags M (K+1)

def wire (i : Fin K) : Wire M w i.val → Addr M w K
  | .input j => .inl j
  | .proof j => .inr (.inl j)
  | .gate j => .inr (.inr ⟨j.val,j.isLt.trans i.isLt⟩)

def pack (z : Cube M) (u : Cube w) (t : Cube K) : Addr M w K → Bool := Sum.elim z (Sum.elim u t)

lemma read_wire (z : Cube M) (u : Cube w) (t : Cube K) (i : Fin K) (v : Wire M w i.val) :
    pack z u t (wire i v) = v.read z u (fun j => t ⟨j.val,j.isLt.trans i.isLt⟩) := by cases v <;> rfl

def row : Events M K → Row (Addr M w K)
  | .inl none => ⟨fun _ => .inr (.inr C.out),fun x => x 0⟩
  | .inl (some i) => .three (.inr (.inr i)) (wire i (C.left i)) (wire i (C.right i))
      fun b x y => !(b ^^ (!(x && y)))
  | .inr i => ⟨fun _ => .inl i.1,fun _ => true⟩

lemma test_iff (z : Cube M) (u : Cube w) (t : Cube K) (i : Option (Fin K)) :
    (row C (.inl i)).eval (pack z u t) = true ↔ C.fail z u t i = false := by
  cases i with
  | none => change t C.out = true ↔ (!(t C.out)) = false; simp
  | some i => simp only [row,Row.eval_three,read_wire,Circuit.fail,Circuit.next]; simp [pack]

def system (hm : 0 < M) : Marked M where
  X := Addr M w K
  E := Events M K
  T := rowTest (row C)
  pin := Sum.inl
  k := K+1
  pos := Nat.succ_pos _
  tag := ⟨Sum.inr,Sum.inr_injective⟩
  marked _ := rfl
  density := by
    simp only [Events,Tags,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    nlinarith [Nat.le_mul_of_pos_left (K+1) hm]

lemma describes (hm : 0 < M) : (system C hm).Describes (fun z => ∃ u, C.reject z u = false) := by
  intro z
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨pack z u (C.trace z u),?_,rfl⟩
    change ∀ e, (row C e).eval _ = true
    rintro (i|i)
    · apply (test_iff ..).mpr
      cases i with
      | none => exact hu
      | some i => rw [Circuit.fail, Circuit.trace, Bool.xor_self]
    · rfl
  · rintro ⟨a,ha,rfl⟩
    let b := (system C hm).word a
    let u : Cube w := fun i => a (.inr (.inl i))
    let t : Cube K := fun i => a (.inr (.inr i))
    have he : pack b u t = a := by
      funext i; change Addr M w K at i; rcases i with _|_|_ <;> rfl
    have hh (i) : C.fail b u t i = false := (test_iff C b u t i).mp (by rw [he]; exact ha _)
    have ht := C.trace_unique b u t (fun i => hh (some i))
    refine ⟨u,?_⟩
    have ho := hh none; rw [ht] at ho; exact ho

lemma size (hm : 0 < M) : 2 * (system C hm).size ≤ (M+w+K+1)^4 := by
  change 2 * (Fintype.card (Events M K) + Fintype.card (Addr M w K)) ≤ _
  simp only [Events,Tags,Addr,Fintype.card_sum,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  have he : 2 * (K+1 + M*(K+1) + (M+(w+K))) ≤ 4 * (M+w+K+1)^2 := by nlinarith
  have hl : 4 ≤ (M+w+K+1)^2 := le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_left (by omega) _)
  exact he.trans ((Nat.mul_le_mul_right _ hl).trans_eq (by ring))
end Near.Gates

/-- Nonuniform PCPP for nondeterministic NAND circuit value. An absolute
seven-query, polynomial-size verifier has perfect completeness and rejects
with probability at least `σ * δ` for every promised relative distance `δ ≤ 1`.
The same test works simultaneously at all distances, even for an empty language. -/
theorem circuit_pcpp : ∃ (t : ℕ) (σ : ℝ), 0 < σ ∧
    ∀ {M w K : ℕ}, 0 < M → ∀ C : Circuit M w K,
    ∃ (p R : ℕ) (T : Fin R → LocalTest M p 7), 0 < R ∧ p+R ≤ (M+w+K+1)^t ∧
      (∀ z u, C.reject z u = false → ∃ π, ∀ i, (T i).reject z π = false) ∧
      ∀ z π (δ : ℝ), δ ≤ 1 → (∀ y u, C.reject y u = false → δ ≤ dist z y / M) →
        σ * δ ≤ localRejection T z π := by
  obtain ⟨d,B,hB,h⟩ := Near.presentation_pcpp
  refine ⟨4*d,1/(B+1),by positivity,?_⟩
  intro M w K hm C
  by_cases hn : ∃ z u, C.reject z u = false
  · obtain ⟨p,R,T,hR,hs,he,hd⟩ := h hm _ _ hn (Near.Gates.describes C hm)
    refine ⟨p,R,T,hR,hs.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (Near.Gates.size C hm) _),
      fun z u hu => he z ⟨u,hu⟩,?_⟩
    intro z π δ _ hδ
    obtain ⟨y,⟨u,hu⟩,hy⟩ := hd z π
    have ht : 0 ≤ localRejection T z π :=
      div_nonneg (Finset.sum_nonneg fun _ _ => val_nn _) (by positivity)
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < B+1)]
    linarith only [ht,hy,hδ y u hu]
  · let T : Fin 1 → LocalTest M 0 7 := fun _ => ⟨fun _ => .inl ⟨0,hm⟩,fun _ => false⟩
    refine ⟨0,1,T,by decide,Nat.succ_le_of_lt (by positivity),fun z u hu => (hn ⟨z,u,hu⟩).elim,?_⟩
    intro z π δ hδ _
    have ht : localRejection T z π = 1 := by simp [T,localRejection,LocalTest.reject,val]
    rw [ht,one_div,inv_mul_le_iff₀ (by positivity : 0 < B+1)]; linarith
end LPPCP
