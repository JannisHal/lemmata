module

public import Lemmata.PerfectComm.Paper.Twice

@[expose] public section

/-! Move the least vertex of every nonempty opposite-side intersection to
the reserve. Charge the remaining mixed vertices at their full weight. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Merge
open Finset Classical
open StabGen (lane lane_size lane_hits lane_mem Labels least least_mem mass_union_le)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
variable {α : Type} {G : SimpleGraph α} {U X V Z : Finset α} {w : α → ℝ}
  {l : Logbook α} {m : ℕ} {p : ℝ}

def pairs (l : Logbook α) := lane l true ×ˢ lane l false
def overlap (X : Finset α) (t : Finset α × Finset α) := X ∩ (t.1 ∩ t.2)
def mixed (X : Finset α) (l : Logbook α) := (pairs l).biUnion (overlap X)
def Unmixed (Y : Finset α) (l : Logbook α) :=
  ∀ x ∈ Y, hits true x l = 0 ∨ hits false x l = 0

lemma mixed_sub (X : Finset α) (l : Logbook α) : mixed X l ⊆ X := by
  intro x hx
  obtain ⟨t,_,h⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp h).1

lemma separate (X : Finset α) (l : Logbook α) : Unmixed (X \ mixed X l) l := by
  intro x hx
  obtain ⟨xx,out⟩ := mem_sdiff.mp hx
  by_contra! h
  obtain ⟨A,ha,xa⟩ := lane_hits (Nat.pos_of_ne_zero h.1)
  obtain ⟨B,hb,xb⟩ := lane_hits (Nat.pos_of_ne_zero h.2)
  exact out (mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨ha,hb⟩,
    mem_inter.mpr ⟨xx,mem_inter.mpr ⟨xa,xb⟩⟩⟩)

lemma pairs_size (len : ∀ f, slots f l ≤ 2*m) : (pairs l).card ≤ 4*m^2 := by
  rw [pairs,card_product]
  exact (Nat.mul_le_mul ((lane_size ..).trans (len true))
    ((lane_size ..).trans (len false))).trans_eq (by ring)

variable [StabGen.Labels α]

def representative (A : Finset α) :=
  if h : A.Nonempty then ({least A h} : Finset α) else ∅

def points (X : Finset α) (l : Logbook α) :=
  (pairs l).biUnion fun t => representative (overlap X t)

lemma points_sub (X : Finset α) (l : Logbook α) : points X l ⊆ mixed X l := by
  intro x hx
  obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
  apply mem_biUnion.mpr
  refine ⟨t,ht,?_⟩
  unfold representative at xt
  split at xt
  next h => rw [mem_singleton.mp xt]; exact least_mem _ h
  next => exact (notMem_empty _ xt).elim

lemma points_size (len : ∀ f, slots f l ≤ 2*m) (X : Finset α) : (points X l).card ≤ 4*m^2 := by
  apply le_trans _ (pairs_size len)
  have one (t) (_ : t ∈ pairs l) : (representative (overlap X t)).card ≤ 1 := by
    unfold representative
    split <;> simp
  exact (card_flat one).trans_eq (Nat.mul_one _)

lemma overlap_mass (nn : NN w) (pp : 0 ≤ p) (log : Logged G w p l)
    (X : Finset α) (t) (ht : t ∈ pairs l) :
    Weighted.mass w (overlap X t \ points X l) ≤ 2*p := by
  rcases (overlap X t).eq_empty_or_nonempty with h | h
  · rw [h,empty_sdiff,Weighted.mass,sum_empty]
    positivity
  let z := least _ h
  have hz : z ∈ overlap X t := least_mem _ h
  have zp : z ∈ points X l := mem_biUnion.mpr
    ⟨t,ht,by rw [representative,dite_eq_left h]; exact mem_singleton_self _⟩
  obtain ⟨za,zb⟩ := mem_inter.mp (mem_inter.mp hz).2
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  have cover : overlap X t \ points X l ⊆ nbr G t.1 z ∪ nbr Gᶜ t.2 z := by
    intro x hx
    obtain ⟨xt,out⟩ := mem_sdiff.mp hx
    obtain ⟨xa,xb⟩ := mem_inter.mp (mem_inter.mp xt).2
    by_cases edge : G.Adj z x
    · exact mem_union.mpr (.inl (mem_nbr.mpr ⟨xa,edge⟩))
    · have ne : z ≠ x := fun e => out (e ▸ zp)
      exact mem_union.mpr (.inr (mem_nbr.mpr ⟨xb,(G.compl_adj ..).mpr ⟨ne,edge⟩⟩))
  exact (nn.cover cover).trans ((add_le_add (log true _ (lane_mem.mp ha) z za)
    (log false _ (lane_mem.mp hb) z zb)).trans_eq (two_mul _).symm)

theorem mixed_mass (nn : NN w) (pp : 0 ≤ p) (log : Logged G w p l)
    (len : ∀ f, slots f l ≤ 2*m) (X : Finset α) :
    Weighted.mass w (mixed X l \ points X l) ≤ 8*(m:ℝ)^2*p := by
  have sub : mixed X l \ points X l ⊆
      (pairs l).biUnion (fun t => overlap X t \ points X l) := by
    intro x hx
    obtain ⟨xm,out⟩ := mem_sdiff.mp hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xm
    exact mem_biUnion.mpr ⟨t,ht,mem_sdiff.mpr ⟨xt,out⟩⟩
  have sz : ((pairs l).card:ℝ) ≤ 4*(m:ℝ)^2 := by exact_mod_cast pairs_size len
  exact (nn.mono sub).trans ((mass_union_le nn (overlap_mass nn pp log X)).trans
    ((mul_le_mul_of_nonneg_right sz (by positivity : 0 ≤ 2*p)).trans_eq (by ring)))

end Lemmata.PerfectComm.Paper.Merge
