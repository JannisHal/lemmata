module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Encode
public import Lemmata.BoundedIndependence.LPPCP.Subdivision

/-! Specialization to a fixed regular ternary system. Install all eight patterns
for every check, once and for all. The instance only selects which four docks
are cheap. Every occurrence has one slot for each of the eight patterns. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.TSP.Xor
variable {n m L : ℕ} {A : System n m}

abbrev Tests (m : ℕ) := Fin m × Cube 3
abbrev Slots (L : ℕ) := Fin L × Cube 3
abbrev Vertex (n m L : ℕ) := Node (Fin n) (Slots L) (Tests m)

lemma site_card (I : Type) [Fintype I] : Fintype.card (Site I) = 2 + 4*Fintype.card I := by
  rw [← Fintype.card_congr (Site.proxyTypeEquiv I)]
  simp; ring

lemma vertex_card (n m L : ℕ) : Fintype.card (Vertex n m L) = n*(2+32*L)+16*m := by
  simp [Vertex,Node,Base,site_card,Slots,Tests,Cube]; ring

lemma city_card (n L : ℕ) : Fintype.card (City (Vertex (3*n) (n*L) L)) = (18+336*L)*n := by
  rw [Fintype.card_prod,vertex_card,Fintype.card_fin]; ring

/-- A fixed ordering of the pins in each triple and of the occurrences of each variable. -/
structure Index (A : System n m) (L : ℕ) extends Subdivision.Pins A where
  pos : 1 ≤ L
  incident : Fin n → Fin L → Fin m
  mem : ∀ v i, v ∈ A (incident v i)
  cover : ∀ v j, v ∈ A j → ∃ i, incident v i = j
  regular : Regular3Xor A L

lemma index_exists (hL : 1 ≤ L) (hA : Regular3Xor A L) : Nonempty (Index A L) := by
  obtain ⟨P⟩ := Subdivision.pins_exist hA
  let e (v : Fin n) : {j // v ∈ A j} ≃ Fin L :=
    Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans (hA.occurrence v))
  refine ⟨⟨P,hL,fun v i => ((e v).symm i).val,fun v i => ((e v).symm i).property,?_,hA⟩⟩
  intro v j hj; exact ⟨e v ⟨j,hj⟩,by rw [Equiv.symm_apply_apply]⟩

variable (D : Index A L)

def pattern (y : Cube n) (j : Fin m) : Cube 3 :=
  fun k => if k = 0 then y (D.a j) else if k = 1 then y (D.b j) else y (D.c j)

def slotBit (v : Fin n) (j : Fin m) (p : Cube 3) : Bool :=
  if v = D.a j then p 0 else if v = D.b j then p 1 else p 2

def layout : Layout (Fin n) (Slots L) (Tests m) where
  order := Tour.someTour _
  first := (⟨0,D.pos⟩,zeroWord 3)
  test v i := (D.incident v i.1,i.2)
  bit v i := slotBit D v (D.incident v i.1) i.2

def free (b : Cube m) (c : Tests m) := (c.2 0 ^^ c.2 1 ^^ c.2 2) = b c.1

lemma present_iff (y : Cube n) (j : Fin m) (p : Cube 3) :
    (layout D).present y (j,p) ↔ p = pattern D y j := by
  constructor
  · intro h
    have he (v) (hv : v ∈ A j) : y v = slotBit D v j p := by
      obtain ⟨i,hi⟩ := D.cover v j hv
      have hh := h v (i,p) (by simp [layout,hi])
      simpa only [layout,hi] using hh
    have ha := he (D.a j) (by simp [D.toPins.row])
    have hb := he (D.b j) (by simp [D.toPins.row])
    have hc := he (D.c j) (by simp [D.toPins.row])
    simp [slotBit,(D.ab j).symm,(D.ac j).symm,(D.bc j).symm] at ha hb hc
    funext k; fin_cases k <;> simp [pattern,ha,hb,hc]
  · rintro rfl v ⟨i,q⟩ h
    change (D.incident v i,q) = (j,pattern D y j) at h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    have hv := D.mem v i
    rw [he,D.toPins.row] at hv
    change y v = slotBit D v (D.incident v i) (pattern D y j)
    rw [he]; simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> simp [slotBit,pattern,(D.ab j).symm,(D.ac j).symm,(D.bc j).symm]

lemma free_pattern (y : Cube n) (b : Cube m) (j : Fin m) :
    free b (j,pattern D y j) ↔ rhs A b y j = false := by
  rw [rhs,xor,Subdivision.eval_pins D.toPins]
  have he : ∀ a b : Bool, (a ^^ b) = false ↔ b = a := by decide
  rw [he]; simp [free,pattern]

lemma payment (b : Cube m) (y : Cube n) :
    ((∑ c, penalty ((layout D).present y c → free b c) : ℕ) : ℝ) = wt (rhs A b y) := by
  rw [Fintype.sum_prod_type,Nat.cast_sum,wt]
  apply sum_congr rfl; intro j _
  rw [sum_eq_single_of_mem (pattern D y j) (mem_univ _)]
  · simp only [present_iff,free_pattern,forall_true_left]
    cases rhs A b y j <;> norm_num [penalty,val]
  · intro p _ hn; exact penalty_yes (fun hp => (hn ((present_iff D _ _ _).mp hp)).elim)

/-- The set of equations a dirty vertex could spoil. A variable vertex can spoil
its incident rows only; a test or its dock can spoil just the row of that test. -/
def footprint (A : System n m) : Vertex n m L → Finset (Fin m)
  | .inl (.inl (v,_)) => univ.filter (fun j => v ∈ A j)
  | .inl (.inr c) | .inr c => {c.1}

lemma footprint_card (hA : Regular3Xor A L) (hL : 1 ≤ L) (u : Vertex n m L) :
    (footprint A u).card ≤ L := by
  rcases u with (⟨v,j⟩|c)|c <;> simp [footprint,hA.occurrence,hL]

/-- Charge every violated equation to the footprint of some dirty vertex. -/
lemma charge {b : Cube m} (R : Routing ((layout D).allowed (free b))) :
    (support (rhs A b (Layout.decode R))).card ≤ R.bad.card * L := by
  classical
  let y := Layout.decode R
  have hs : support (rhs A b y) ⊆ R.bad.biUnion (footprint A) := by
    intro j hj; by_contra hn
    have hc : Layout.extra (j,pattern D y j) ∉ R.bad := by
      intro h; exact hn (mem_biUnion.mpr ⟨_,h,by simp [footprint]⟩)
    have hv (v : Fin n) (i : Slots L) (he : (layout D).test v i = (j,pattern D y j)) :
        Layout.cleanVar R v := by
      intro u hu
      have h : D.incident v i.1 = j := congrArg Prod.fst he
      have hm := D.mem v i.1; rw [h] at hm
      exact hn (mem_biUnion.mpr ⟨_,hu,by simp [footprint,hm]⟩)
    have hp := Layout.sound R hc hv ((present_iff D y j _).mpr rfl)
    have he := (free_pattern D y b j).mp hp
    rw [show rhs A b y j = true from (mem_filter.mp hj).2] at he; contradiction
  exact (card_le_card hs).trans (card_biUnion_le.trans (sum_le_card_nsmul R.bad
    (fun z => (footprint A z).card) L (fun z _ => footprint_card D.regular D.pos z)))

def distance (b : Cube m) : Metric12 (City (Vertex n m L)) := metric ((layout D).allowed (free b))

lemma large (hm : 0 < m) : 3 ≤ Fintype.card (Vertex n m L) := by rw [vertex_card]; omega

/-- A common, exact assignment-to-Hamiltonian-tour encoding, with no residual. -/
theorem forward (hm : 0 < m) (y : Cube n) :
    ∃ (U : Tour (City (Vertex n m L))) (z : City (Vertex n m L)), ∀ b : Cube m,
      length (distance D b) U = Fintype.card (City (Vertex n m L)) + wt (rhs A b y) ∧
        (distance D b).d z (U.val z) = 1 := by
  obtain ⟨U,z,hU⟩ := (layout D).encode_metric y (large hm)
  exact ⟨U,z,fun b => by simpa only [distance,payment] using hU (free b)⟩

/-- An arbitrary symmetric tour with `r` length-two edges decodes to an assignment
violating at most `2*L*r` rows. The derived tour bound is a minimization bound. -/
theorem reverse (hm : 0 < m) {b : Cube m} {d : ℝ} (hd : Minimum A b d)
    (U : Tour (City (Vertex n m L))) :
    Fintype.card (City (Vertex n m L)) + d/(2*L:ℝ) ≤ length (distance D b) U := by
  have hl := large (n := n) (L := L) hm
  obtain ⟨R,hR⟩ := Split.project ((layout D).allowed (free b)) U hl
  have h := hd.1 (Layout.decode R)
  rw [wt_card] at h
  rw [distance,metric,length_graph _ _ U (cities hl)]
  apply add_le_add le_rfl
  have hp := D.pos
  rw [div_le_iff₀ (by positivity)]
  apply h.trans
  have hcard := (charge D R).trans (Nat.mul_le_mul_right L hR)
  rw [← mul_assoc]; exact_mod_cast (by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hcard :
    (support (rhs A b (Layout.decode R))).card ≤ defects (cheap ((layout D).allowed (free b))) U * 2 * L)
end LPPCP.TSP.Xor
