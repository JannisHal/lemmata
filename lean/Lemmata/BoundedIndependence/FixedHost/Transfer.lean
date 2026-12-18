module

public import Lemmata.BoundedIndependence.FixedHost.Encoder
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
The finite simulation for every choice of triples. The price list can be
specified at every target. Its gap holds for one entire translate. Neither
a graph nor a decoding, enumeration, wiring or rank hypothesis is required.
-/
namespace FixedHost
open Finset
variable {X Y V J : Type} [Fintype X] [Fintype Y]

def Pricing.pull (P : Pricing X) (e : Y ≃ X) : Pricing Y where
  cheap u v := P.cheap (e u) (e v)
  symm _ _ := P.symm _ _

def Circuit.pull (C : Circuit X) (e : Y ≃ X) : Circuit Y where
  w u v := C.w (e u) (e v)
  symm _ _ := C.symm _ _
  zero _ := C.zero _
  binary _ _ := C.binary _ _
  cap u := by rw [Equiv.sum_comp]; exact C.cap _
  cut S hn ho := by
    obtain ⟨y,hy⟩ := ho
    have h : e y ∉ S.map e.toEmbedding := by
      intro hm
      obtain ⟨i,hi,he⟩ := mem_map.mp hm
      exact hy ((e.injective he) ▸ hi)
    have hc := C.cut (S.map e.toEmbedding) hn.map ⟨e y,h⟩
    simp only [sum_map,card_map] at hc
    exact hc
  full u := by rw [Equiv.sum_comp]; exact C.full _

lemma Circuit.pull_cost (C : Circuit X) (P : Pricing Y) (e : Y ≃ X) :
    (C.pull e).twiceCost P = C.twiceCost (P.pull e.symm) := by
  let f := fun u v => (if P.cheap (e.symm u) (e.symm v) then 1 else 2)*C.w u v
  have he : (∑ u, ∑ v, f (e u) (e v)) = ∑ u, ∑ v, f u v := by
    simp only [Equiv.sum_comp]
    exact e.sum_comp (fun u => ∑ v, f u v)
  simp only [f,e.symm_apply_apply] at he
  exact he

variable [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]

/-- Every variable is read in a fixed order, using each occurrence once. -/
noncomputable def collect (S : J → Finset V) (ht : ∀ j, (S j).card = 3) : Ordered V J where
  vars := S
  used j := card_pos.mp (by rw [ht]; decide)
  ord v := (univ.filter (fun j => v ∈ S j)).toList
  unique _ := nodup_toList _
  complete _ := toList_toFinset _

/-- Weight of b + A(x+y) over the binary field, as a natural number. -/
def crossWeight (S : J → Finset V) (b : J → Bool) (x y : V → Bool) : ℕ :=
  ∑ j, (b j ^^ parity (S j) (fun v => x v ^^ y v)).toNat

omit [Fintype V] in
lemma Ordered.translate_loss (A : Ordered V J) (b : J → Bool) (x y : V → Bool) :
    A.failures (A.rhs b x) y = crossWeight A.vars b x y := by
  refine sum_congr rfl ?_
  intro j _
  rw [sum_xor,Ordered.rhs]
  cases b j <;> cases parity (A.vars j) x <;> cases parity (A.vars j) y <;> decide

/-- N=81003n+2+p. Scale by two because circuit costs count both directions.
    Expanding the last inequality gives cost ≥ 1.0034*(N+3000n/10000).
    The middle equality is simultaneous for every shift and assignment. -/
theorem finite_transfer (N n : ℕ) (hn : 1000 ≤ n) (hN₁ : 81003*n+2 ≤ N)
    (hN₂ : N ≤ 81003*n+81004)
    (hv : Fintype.card V = 3*n) (hj : Fintype.card J = 3000*n)
    (S : J → Finset V) (ht : ∀ j, (S j).card = 3) :
    ∃ (b : J → Bool) (D : (V → Bool) → Pricing (Fin N))
      (tour : (V → Bool) → Circuit (Fin N)),
      (∀ x y, (tour y).twiceCost (D x) = 2*(N+crossWeight S b x y)) ∧
      (∀ x, ∀ C : Circuit (Fin N), 2*10034*(10000*N+3000*n) ≤
          10000*10000*C.twiceCost (D x)) := by
  let _ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let A := collect S ht
  have htA : ∀ j, (A.vars j).card = 3 := ht
  let p := N-(81003*n+2)
  have hc : Fintype.card (Blueprint.cities A p) = N := by
    rw [City.size _ _ htA,hj,hv]
    unfold p
    omega
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨b,hb⟩ := (Blueprint.strips A p).metric_bound n hn hv hj ht (hc.le.trans hN₂)
  let price := fun x => Blueprint.price A p (A.rhs b x)
  refine ⟨b,(fun x => (price x).pull e.symm),
    (fun y => (Blueprint.tour A p y htA).pull e.symm),?_,?_⟩
  · intro x y
    rw [Circuit.pull_cost]
    have he : ((price x).pull e.symm).pull e.symm.symm = price x := by
      unfold Pricing.pull
      simp
    rw [he]
    change (Blueprint.tour A p y htA).twiceCost (Blueprint.price A p (A.rhs b x)) = _
    rw [Blueprint.exact_cost,Ordered.translate_loss,hc]
    rfl
  · intro x C
    have hh := hb x (C.pull e)
    rw [Circuit.pull_cost,hc] at hh
    exact hh

theorem all_sizes (N : ℕ) (hN : 81003002 ≤ N) (n : ℕ) (hn : n = (N-2)/81003)
    (S : Fin (3000*n) → Finset (Fin (3*n))) (ht : ∀ j, (S j).card = 3) :
    ∃ (b : Fin (3000*n) → Bool) (D : (Fin (3*n) → Bool) → Pricing (Fin N))
      (tour : (Fin (3*n) → Bool) → Circuit (Fin N)),
      (∀ x y, (tour y).twiceCost (D x) = 2*(N+crossWeight S b x y)) ∧
      (∀ x, ∀ C : Circuit (Fin N), 2*10034*(10000*N+3000*n) ≤
          10000*10000*C.twiceCost (D x)) :=
  finite_transfer N n (by omega) (by omega) (by omega) (Fintype.card_fin _)
    (Fintype.card_fin _) S ht

end FixedHost
