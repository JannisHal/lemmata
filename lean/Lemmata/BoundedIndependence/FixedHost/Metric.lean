module

public import Lemmata.BoundedIndependence.FixedHost.Layout
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A symmetric {1,2} metric from the layout. Only the local neighbor
    relation enters its definition, independently of any tour. -/
namespace FixedHost
open Finset
variable {X V J : Type} [DecidableEq X] [DecidableEq V] [DecidableEq J]
    [Fintype X] [Fintype V] [Fintype J]

def Pricing.distance (P : Pricing X) (x y : X) : ℕ :=
  if x = y then 0 else if P.cheap x y then 1 else 2

omit [Fintype X] in
theorem Pricing.metric (P : Pricing X) (x y z : X) :
    (P.distance x y = 0 ↔ x = y) ∧
    P.distance x y = P.distance y x ∧
    P.distance x y ≤ P.distance x z + P.distance z y := by
  refine ⟨?_,?_,?_⟩
  · unfold distance
    split_ifs <;> simp_all
  · unfold distance
    simp only [P.symm x y, eq_comm (a := x) (b := y)]
  · by_cases h : x = z
    · subst z; simp [distance]
    by_cases h' : z = y
    · subst z; simp [distance]
    unfold distance
    split_ifs <;> omega

/-- A directed permission at one endpoint of an undirected pair. -/
def Tile.permits (t : Tile X) (x y : X) : Prop :=
  (x = t.pt 0 → y = t.pt 1 ∨ y = t.pt 4 ∨ y = t.before) ∧
  (x = t.pt 1 → y = t.pt 0 ∨ y = t.pt 2) ∧
  (x = t.pt 2 → y = t.pt 1 ∨ y = t.pt 3 ∨ y ∈ t.cs) ∧
  (x = t.pt 3 → y = t.pt 2 ∨ y = t.pt 4 ∨ y = t.pt 7) ∧
  (x = t.pt 4 → y = t.pt 3 ∨ y = t.pt 5 ∨ y = t.pt 0) ∧
  (x = t.pt 5 → y = t.pt 4 ∨ y = t.pt 6 ∨ y ∈ t.ds) ∧
  (x = t.pt 6 → y = t.pt 5 ∨ y = t.pt 7) ∧
  (x = t.pt 7 → y = t.pt 6 ∨ y = t.pt 3 ∨ y = t.after)

def RowShape.permits {vs : Finset V} (S : RowShape X V vs) (b : Bool) (x y : X) : Prop :=
  (∀ i, (S.t i).permits x y) ∧
  (x = S.u → y ∈ S.uOuter ∨ y = S.v ∨ y ∈ S.cs ∨ y ∈ S.ds) ∧
  (x = S.v → y ∈ S.vOuter ∨ y = S.u ∨ y ∈ S.cs) ∧
  (x = S.u → b = false → y ∉ S.ds) ∧
  (x = S.u → b = true → y ∉ S.cs ∧ y ≠ S.v)

omit [DecidableEq V] [Fintype V] in
lemma RowShape.induced {vs : Finset V} (S : RowShape X V vs) (G : SubtourFree X)
    (b : Bool) (hc : ∀ {x y}, 0 < G.w x y → S.permits b x y) :
    RowGraph G S b where
  wires i := {
    at0 := fun _ h => ((hc h).1 i).1 rfl
    at1 := fun _ h => ((hc h).1 i).2.1 rfl
    at2 := fun _ h => ((hc h).1 i).2.2.1 rfl
    at3 := fun _ h => ((hc h).1 i).2.2.2.1 rfl
    at4 := fun _ h => ((hc h).1 i).2.2.2.2.1 rfl
    at5 := fun _ h => ((hc h).1 i).2.2.2.2.2.1 rfl
    at6 := fun _ h => ((hc h).1 i).2.2.2.2.2.2.1 rfl
    at7 := fun _ h => ((hc h).1 i).2.2.2.2.2.2.2 rfl
  }
  onU _ h := (hc h).2.1 rfl
  onV _ h := (hc h).2.2.1 rfl
  noD hb _ hm := by
    by_contra hn
    exact (hc (Nat.pos_of_ne_zero hn)).2.2.2.1 rfl hb hm
  noC hb _ hm := by
    by_contra hn
    exact ((hc (Nat.pos_of_ne_zero hn)).2.2.2.2 rfl hb).1 hm
  noUV hb := by
    by_contra hn
    exact ((hc (Nat.pos_of_ne_zero hn)).2.2.2.2 rfl hb).2 rfl

namespace Layout
variable {A : Host V J} (L : Layout A X) (b : J → Bool)

def permits (x y : X) : Prop :=
  (∀ j, (L.shape j).permits (b j) x y) ∧ (x ∈ L.guards → y ∈ L.neighbors x)

noncomputable def pricing : Pricing X := by
  classical
  exact {
    cheap := fun x y => decide (L.permits b x y ∧ L.permits b y x)
    symm := fun x y => by simp [and_comm]
  }

variable (C : Circuit X)

lemma permitted {x y : X} (h : 0 < (C.retain (L.pricing b)).w x y) : L.permits b x y := by
  classical
  simp only [Circuit.retain, pricing, decide_eq_true_eq] at h
  split at h
  · exact ‹L.permits b x y ∧ L.permits b y x›.1
  · omega

lemma inducedRow (j : J) : RowGraph (C.retain (L.pricing b)) (L.shape j) (b j) :=
  (L.shape j).induced _ _ (fun h => (L.permitted b C h).1 j)

/-- The selected tour is arbitrary. The only other data are a layout and
    a target. Both the number of costly edges and the ledger are derived. -/
theorem incidence :
    ∃ r : ℕ, C.twiceCost (L.pricing b) = 2*(Fintype.card X + r) ∧
      Nonempty (Ledger A b r) := by
  let G := C.retain (L.pricing b)
  obtain ⟨k,hk⟩ := G.double_edges univ
  change (∑ x, G.deg x) = 2*k at hk
  have he : (∑ x, G.loss x) + (∑ x, G.deg x) = 2 * Fintype.card X := by
    rw [← sum_add_distrib, sum_const_nat (m := 2) (fun x _ => G.loss_add x), card_univ,
      Nat.mul_comm]
  let r := Fintype.card X - k
  have hp : (∑ x, G.loss x) = 2*r := by unfold r; omega
  have hg : ∀ x ∈ L.guards, ∀ y, 0 < G.w x y → y ∈ L.neighbors x :=
    fun _ hx _ hy => (L.permitted b C hy).2 hx
  refine ⟨r,?_,⟨L.ledger G (L.inducedRow b C) hg hp.le⟩⟩
  rw [C.payment]
  change 2 * Fintype.card X + (∑ x, G.loss x) = _
  omega

theorem tour_decode :
    ∃ y, 2 * A.loss b y ≤ 3 * (C.twiceCost (L.pricing b) - 2*Fintype.card X) := by
  obtain ⟨r,he,⟨T⟩⟩ := L.incidence b C
  obtain ⟨y,hy⟩ := T.decode
  exact ⟨y,by omega⟩

theorem tour_bound (n : ℕ) (hn : 2000 ≤ n) (hN : Fintype.card X ≤ 185*n + 184)
    (hd : ∀ y, 1373*(7*n) ≤ 10000*A.loss b y) :
    2*100173*(50000*Fintype.card X+7*n) ≤
      100000*50000*C.twiceCost (L.pricing b) := by
  obtain ⟨r,he,⟨T⟩⟩ := L.incidence b C
  have := decoded_slack T n _ hn hN hd
  omega

end Layout
end FixedHost
