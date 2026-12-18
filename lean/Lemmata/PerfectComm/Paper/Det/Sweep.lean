module

public import Lemmata.PerfectComm.Paper.Det.History

@[expose] public section

/-! The 2m-step deterministic sweep. The sample measure, original
weights and both lists are fixed before the first message. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
open Lemmata.PerfectComm (Perfect)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {l s : Logbook α} {i : ℕ}
  {U V Y S C : Finset α} {R : α → Finset ℕ} {μ ν : α → ℝ} {p q : ℝ} {c : Slot}

structure Record (c : Slot) (G : SimpleGraph α) (Y : Finset α) (l : Logbook α)
    (μ ν : α → ℝ) (p q : ℝ) (R : α → Finset ℕ) (i : ℕ)
    (U : Finset α) (s : Logbook α) (h : History α c.m) : Prop where
  len : ∀ f, slots f s = (colors c.m f i).card
  log : Logged G μ c.tol s
  inside : ∀ f T, (f,T) ∈ s → T ⊆ Y
  names : ∀ j < i, (entry h j).card ≤ 4*c.m+10
  charge : ∀ j < i,
    let z := weights G ν q R h j
    Weighted.mass z (Sweep.members R j ∩ shadow (color G (who c.m j)) univ (entry h j)) ≤
      10*c.θ * Weighted.mass z univ
  cover : ∃ E, Weighted.mass μ E ≤ i*allowance c p ∧ ∀ x ∈ U, x ∈ Y → 0 < need l x → x ∉ E →
    (left G l h i x).card ≤ freq s x

variable {h : History α c.m}

lemma Record.push (rec' : Record c G Y l μ ν p q R i V s h) (nn : NN μ)
    (sub : U ⊆ V) (hi : i < 2*c.m)
    (o : Output c (color G (who c.m i)) (zone l Y (who c.m i)) (Sweep.members R i) μ
      (weights G ν q R h i) p U S C) :
    Record c G Y l μ ν p q R (i+1) U ((who c.m i,S)::s) (extend h i C) := by
  refine ⟨?_,rec'.log.cons o.sparse,?_,?_,?_,?_⟩
  · intro f
    simp only [colors_count,slots,rec'.len,eq_comm (a:=f)]
  · intro f T ht
    rcases List.mem_cons.mp ht with eq | later
    · cases eq; exact o.subset.trans (filter_subset ..)
    · exact rec'.inside _ _ later
  · intro j hj
    by_cases ne : j = i
    · rw [ne,current h C hi]; exact o.small
    · rw [old h C ne]; exact rec'.names j (by omega)
  · intro j hj
    dsimp only
    rw [unchanged (by omega : j ≤ i)]
    by_cases ne : j = i
    · rw [ne,current h C hi]; exact o.cost
    · rw [old h C ne]; exact rec'.charge j (by omega)
  · obtain ⟨E,em,cov⟩ := rec'.cover
    obtain ⟨B,bm,keep⟩ := o.lost
    refine ⟨E ∪ B,((nn.join ..).trans (add_le_add em bm)).trans_eq (by push_cast; ring),?_⟩
    intro x xu xy need' out
    obtain ⟨xe,xb⟩ := notMem_union.mp out
    have le := cov x (sub xu) xy need' xe
    rw [left_update hi,freq_add]
    split
    next yes =>
      have xs := keep x xu (zone_mem xy need' yes.1) xb yes.2
      rw [ite_eq_left xs]
      omega
    next => omega

abbrev State (α : Type) (m : ℕ) := Logbook α × History α m

variable [StabGen.Labels α]

def sweep (c : Slot) (G : SimpleGraph α) (V Y : Finset α) (l : Logbook α)
    (μ ν : α → ℝ) (q : ℝ) (R : α → Finset ℕ) : ℕ → Tree α (State α c.m)
  | 0 => .done V ([],fun _ => ∅)
  | i+1 =>
      (sweep c G V Y l μ ν q R i).bind fun W r =>
        let f := who c.m i
        let z := weights G ν q R r.2 i
        (slot c (color G f) f W (zone l Y f) (Sweep.members R i) (lane l f) μ z).bind
          fun U a => .done U ((f,a.1)::r.1,extend r.2 i a.2)

theorem sweep_ok (pg : Perfect G) (pr : Prob μ) (nz : NN ν) (pq : 0 < q)
    (stable : ∀ j < 2*c.m, (color G (who c.m j))ᶜ.IsClique (Sweep.members R j : Set α))
    (ok : c.Valid) (hk : 1 ≤ c.k) (hp : 0 ≤ p) (len : ∀ f, slots f l ≤ 2*c.m)
    (log : Logged G μ p l) (V Y : Finset α) (lim : i ≤ 2*c.m) :
    Checked G V (i*toll c) (sweep c G V Y l μ ν q R i) fun U r =>
      Record c G Y l μ ν p q R i U r.1 r.2 := by
  induction i with
  | zero =>
    rw [sweep]
    apply Checked.done
    exact ⟨by simp [slots,colors],by simp [Logged],by simp,by simp,by simp,∅,by simp [Weighted.mass],
      fun x _ _ _ _ => by simp [left,colors]⟩
  | succ i ih =>
    rw [sweep,Nat.succ_mul]
    apply (ih (by omega)).bind
    intro W _ r prior
    let f := who c.m i
    have sz := (lane_size l f).trans (len f)
    have sp (T) (ht : T ∈ lane l f) : Sparse (color G f) μ T p := log f T (lane_mem.mp ht)
    have occ (x) (hx : x ∈ zone l Y f) : ∃ T ∈ lane l f, x ∈ T :=
      lane_hits (mem_filter.mp hx).2
    have out := slot_ok pg pr (weights_nn nz pq G R r.2 i) (stable i lim) ok hk hp sz sp occ W
    apply out.thenDo (n:=0) le_rfl
    intro U sub o post
    exact .done (prior.push pr.1 sub lim post)

end Lemmata.PerfectComm.Paper.Det
