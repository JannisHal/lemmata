module

public import Lemmata.PerfectComm.Deterministic.Slot

@[expose] public section

/-! Run all m colors in one orientation. Public center tables are
retained so that the test used at the end is one of the tests that
were fixed before drawing the sample. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sweep
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open MergeCheck

variable {α : Type} {G F : SimpleGraph α} {U X V C : Finset α}
  {f : Bool} {A : Finset (Finset α)} {p q : ℝ} {μ ν : α → ℝ} {i j : ℕ}
  {h : ℕ → Finset α} {R : α → Finset ℕ} {l : Logbook α} {c : Slot}

def blocked (F : SimpleGraph α) (h : ℕ → Finset α) (i : ℕ) (x : α) : Finset ℕ :=
  (range i).filter fun j => ∃ v ∈ h j, F.Adj v x

def remaining (F : SimpleGraph α) (h : ℕ → Finset α) (i : ℕ) (x : α) :=
  (range i \ blocked F h i x).card

def extend (h : ℕ → Finset α) (i : ℕ) (C : Finset α) (j : ℕ) :=
  if j = i then C else h j

theorem same {g : ℕ → Finset α} (eq : ∀ j < i, g j = h j) (F : SimpleGraph α) :
    blocked F g i = blocked F h i := by
  funext x
  exact filter_congr fun j hj => by rw [eq j (mem_range.mp hj)]

theorem snapshot (le : j ≤ i) :
    balance ν q R (blocked F h i) j = balance ν q R (blocked F h j) j := by
  funext x
  have eq : blocked F h i x ∩ range j = blocked F h j x ∩ range j := by
    ext a
    simp only [blocked,mem_inter,mem_filter,mem_range]
    exact ⟨fun ⟨⟨_,p⟩,s⟩ => ⟨⟨s,p⟩,s⟩,fun ⟨⟨_,p⟩,s⟩ => ⟨⟨s.trans_le le,p⟩,s⟩⟩
  simp only [balance,eq]

theorem update {x : α} :
    remaining F (extend h i C) (i+1) x = remaining F h i x +
      (if ∃ v ∈ C, F.Adj v x then 0 else 1) := by
  have before : i ∉ range i \ blocked F h i x :=
    fun hi => (mem_range.mp (mem_sdiff.mp hi).1).false
  unfold remaining
  split
  next seen =>
    have eq : range (i+1) \ blocked F (extend h i C) (i+1) x = range i \ blocked F h i x := by
      ext a
      by_cases ha : a = i
      · simp [ha,blocked,extend]
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using seen⟩
      · simp [range_add_one,blocked,extend,ha]
    rw [eq,add_zero]
  next out =>
    have eq : range (i+1) \ blocked F (extend h i C) (i+1) x =
        insert i (range i \ blocked F h i x) := by
      ext a
      by_cases ha : a = i
      · simp [ha,blocked,extend]
        intro hi
        exact out (by simpa using (mem_filter.mp hi).2)
      · simp [range_add_one,blocked,extend,ha]
    rw [eq,card_insert_of_notMem before]

variable [Fintype α]

def members (R : α → Finset ℕ) (j : ℕ) := univ.filter fun x => j ∈ R x

def weights (F : SimpleGraph α) (ν : α → ℝ) (q : ℝ) (R : α → Finset ℕ)
    (h : ℕ → Finset α) (j : ℕ) :=
  balance ν q R (blocked F h j) j

omit [Fintype α] in
theorem weights_nn (nz : NN ν) (pq : 0 < q) (F : SimpleGraph α)
    (R : α → Finset ℕ) (h : ℕ → Finset α) (j : ℕ) :
    NN (weights F ν q R h j) :=
  fun x => mul_nonneg (nz x) (pow_nonneg pq.le _)

structure Report (c : Slot) (G : SimpleGraph α) (f : Bool) (X : Finset α)
    (μ ν : α → ℝ) (p q : ℝ) (R : α → Finset ℕ) (i : ℕ) (U : Finset α)
    (l : Logbook α) (h : ℕ → Finset α) : Prop where
  length : l.length = i
  log : Logged G μ c.tol l
  lane : ∀ b S, (b,S) ∈ l → b = f ∧ S ⊆ X
  names : ∀ j < i, (h j).card ≤ 4*c.m+12
  charge : ∀ j < i,
    let z := weights (color G f) ν q R h j
    Weighted.mass z (members R j ∩ shadow (color G f) univ (h j)) ≤ 12*c.θ * Weighted.mass z univ
  cover : ∃ E, Weighted.mass μ E ≤ i*c.allowance p ∧
    ∀ x ∈ U, x ∈ X → x ∉ E → remaining (color G f) h i x ≤ hits f x l

theorem Report.push (rep : Report c G f X μ ν p q R i V l h) (nn : NN μ)
    (sub : U ⊆ V) {S : Finset α}
    (o : c.Output (color G f) X (members R i) μ (weights (color G f) ν q R h i) p U S C) :
    Report c G f X μ ν p q R (i+1) U ((f,S)::l) (extend h i C) := by
  have eq (j) (hj : j ≤ i) :
      weights (color G f) ν q R (extend h i C) j = weights (color G f) ν q R h j := by
    unfold weights
    rw [same (g:=extend h i C) (h:=h) (i:=j)
      (fun a ha => ite_eq_right (ha.trans_le hj).ne)]
  refine ⟨by simp [rep.length],rep.log.cons o.sparse,?_,?_,?_,?_⟩
  · intro b T ht
    rcases List.mem_cons.mp ht with h | h
    · cases h; exact ⟨rfl,o.subset⟩
    · exact rep.lane b T h
  · intro j hj
    by_cases ji : j = i
    · simpa only [extend,ji,↓reduceIte] using o.small
    · simpa only [extend,ite_eq_right ji] using rep.names j (by omega)
  · intro j hj
    rw [eq j (by omega)]
    by_cases ji : j = i
    · subst j
      simpa only [extend,↓reduceIte] using o.cost
    · simpa only [extend,ite_eq_right ji] using rep.charge j (by omega)
  · obtain ⟨E,em,ec⟩ := rep.cover
    obtain ⟨B,bm,bc⟩ := o.lost
    refine ⟨E ∪ B,((nn.join ..).trans (add_le_add em bm)).trans_eq (by push_cast; ring),?_⟩
    intro x xu xx good
    have low := ec x (sub xu) xx (fun he => good (mem_union.mpr (.inl he)))
    have more := bc x xu xx (fun hb => good (mem_union.mpr (.inr hb)))
    rw [update,hits]
    split
    · split <;> omega
    next no =>
      have xs := more (fun seen => no (mem_shadow.mp seen).2)
      simp only [xs,and_self,↓reduceIte]
      omega

variable [Labels α]

def run (c : Slot) (G : SimpleGraph α) (f : Bool) (V X : Finset α)
    (A : Finset (Finset α)) (μ ν : α → ℝ) (q : ℝ) (R : α → Finset ℕ) :
    ℕ → Tree α (Logbook α × (ℕ → Finset α))
  | 0 => .done V ([],fun _ => ∅)
  | i+1 =>
      (run c G f V X A μ ν q R i).bind fun W r =>
        let z := weights (color G f) ν q R r.2 i
        (c.run (color G f) f W X (members R i) A μ z).bind fun U a =>
          .done U ((f,a.1)::r.1,extend r.2 i a.2)

theorem run_ok (short : Short (color G f)) (prob : Prob μ) (nz : NN ν) (pq : 0 < q)
    (st : ∀ j < c.m, (color G f)ᶜ.IsClique (members R j : Set α)) (ok : c.Valid)
    (hp : 0 ≤ p) (len : A.card ≤ 2*c.m) (sp : ∀ T ∈ A, Sparse (color G f) μ T p)
    (occ : ∀ x ∈ X, ∃ T ∈ A, x ∈ T) (V : Finset α) (lim : i ≤ c.m) :
    Checked G V (i*c.bits) (run c G f V X A μ ν q R i) fun U r =>
      Report c G f X μ ν p q R i U r.1 r.2 := by
  induction i with
  | zero =>
    rw [run]
    apply Checked.done
    exact ⟨rfl,by simp [Logged],by simp,by simp,by simp,∅,by simp [Weighted.mass],
      fun x _ _ _ => by simp [remaining,blocked,hits]⟩
  | succ i ih =>
    rw [run,Nat.succ_mul]
    apply (ih (by omega)).bind
    intro W _ r rep
    apply (Slot.run_ok short prob (weights_nn nz pq _ _ r.2 i) (st i lim) ok hp len sp occ W).thenDo
      (n:=0) le_rfl
    intro U sub o out
    exact .done (rep.push prob.1 sub out)

end Lemmata.PerfectComm.StabGen.Sweep
