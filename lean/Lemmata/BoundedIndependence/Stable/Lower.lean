module

public import Lemmata.BoundedIndependence.Stable.Conflict
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! From the signed test to Lemmata's fixed-graph LP and real SDP models. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace Stable
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

def value (W : Finset V) (s : Sol G) : ℝ := (s.val ∩ W).card

def table (a : ℝ) : Matrix (Finset V) (Sol G) ℝ := fun W s =>
  a * independentSetOpt G W - value G W s

def fcSD (a : ℝ) := fcSDP 1 (value G) (fun W => a * independentSetOpt G W) (independentSetOpt G)

lemma certificates (a : ℝ) : sdpRank (table G a) ≤ fcSD G a ∧ fcSD G a ≤ fcIndependentSet G a := by
  let C := fun W => a * independentSetOpt G W
  let M := problemSlack 1 (value G) C (independentSetOpt G)
  have all (W) : IsSoundInstance 1 (value G) (independentSetOpt G) W := fun s => by
    simpa only [one_mul,value] using le_independentSetOpt G W s
  have he : table G a = M.submatrix (fun W => ⟨W,all W⟩) id := by
    ext W s; exact (one_mul _).symm
  unfold fcSD fcIndependentSet
  rw [Proof.fcSDP_eq one_ne_zero,Proof.fcLP_eq one_ne_zero,he]
  exact ⟨Proof.sdpRank_submatrix_le M _ _,Proof.sdpRank_le_lpRank M⟩

lemma upper [Fintype V] {W : Finset V} {t : ℝ} (h : ∀ s, value G W s ≤ t) :
    independentSetOpt G W ≤ t := by
  obtain ⟨s,hs,eq⟩ := exists_independentSet_eq G W
  rw [← eq]; exact h ⟨s,hs⟩
end

variable {I B V : Type} [Fintype I] [Fintype B] [Fintype V] [DecidableEq I]
  [DecidableEq B] [DecidableEq V] {k d N w L : ℕ}

abbrev Charts (e : B × Fin k ≃ I) (S : I → Finset V) (w N : ℕ) :=
  Names (fun j => (tests e j).biUnion S) (2^(k*w)) N

omit [Fintype V] in
/-- The graph is fixed by the supports, before any choice of shift. -/
theorem transfer [Nonempty B] (e : B × Fin k ≃ I) (S : I → Finset V)
    (width : ∀ i, (S i).card ≤ w) (uses : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ L)
    (room : Fintype.card B * 2^(k*w) ≤ N) :
    Nonempty (Charts e S w N) ∧ ∀ H : Charts e S w N,
    Bounded H.graph (k*w*L*2^(k*w)) ∧ ∀ (u : Cube I) (a : ℝ),
      0 ≤ a → (∀ y, a * (agree e u (evaluate S y)).card ≤ (Fintype.card B : ℝ)/2) →
      sdpRank (fun x y => slack e (evaluate S y) (translate S u x)) ≤ sdpRank (table H.graph a) := by
  let U := fun j => (tests e j).biUnion S
  have hw (j) : (U j).card ≤ k*w :=
    (card_biUnion_le_card_mul _ _ w (fun i _ => width i)).trans (by rw [count_tests])
  have hu (v) : (univ.filter fun j => v ∈ U j).card ≤ L := by
    apply le_trans _ (uses v)
    refine le_trans (b := ((univ.filter fun i => v ∈ S i).image fun i => (e.symm i).1).card)
      (card_le_card ?_) card_image_le
    intro j hj
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (mem_filter.mp hj).2
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv⟩,owner e hi⟩
  refine ⟨names U hw room,fun H => ⟨H.bounded hw hu,?_⟩⟩
  intro u a ha far
  let W := fun x => H.price e S (translate S u x)
  let t := (Fintype.card B : ℝ)⁻¹
  have eq (x y) : value H.graph (W x) (H.code y) = (agree e (translate S u x) (evaluate S y)).card := by
    rw [value,H.exact_value e S (fun j i hi => subset_biUnion_of_mem S hi)]
  have hh (x) : a * independentSetOpt H.graph (W x) ≤ (Fintype.card B : ℝ)/2 := by
    obtain ⟨s,hs,h⟩ := exists_independentSet_eq H.graph (W x)
    obtain ⟨y,hy⟩ := H.dominates e S ⟨s,hs⟩ (translate S u x)
    rw [← h]
    apply le_trans (mul_le_mul_of_nonneg_left (show ((s ∩ W x).card:ℝ) ≤
      value H.graph (W x) (H.code y) from Nat.cast_le.mpr hy) ha)
    rw [eq,agree_translate]; exact far _
  let b := fun x => 1/2 - t * (a * independentSetOpt H.graph (W x))
  have hb (x) : 0 ≤ b x := by
    have hl := mul_le_mul_of_nonneg_left (hh x) (show 0 ≤ t by unfold t; positivity)
    rw [← mul_div_assoc,show t * Fintype.card B = 1 from inv_mul_cancel₀ (by positivity)] at hl
    exact sub_nonneg.mpr hl
  let M := (table H.graph a).submatrix W H.code
  have he : (fun x y => slack e (evaluate S y) (translate S u x)) =
      (fun x y => t * M x y + b x) := by
    funext x y
    change _ = t * (a * independentSetOpt H.graph (W x) - value H.graph (W x) (H.code y)) + _
    rw [eq,slack]; unfold b t; ring
  rw [he]
  exact (Proof.sdpRank_shift_le _ b hb).trans ((Proof.sdpRank_scaleRows_le M (fun _ => t)
    (fun _ => by unfold t; positivity)).trans (Proof.sdpRank_submatrix_le _ _ _))

omit [DecidableEq V] [DecidableEq B] in
lemma shift (e : B × Fin k ≃ I) (S : I → Finset V) {a : ℝ} (ha : 1 ≤ a)
    (hk : 4*a ≤ k) (hv : Fintype.card V ≤ Fintype.card B) :
    ∃ u, ∀ y, a * (agree e u (evaluate S y)).card ≤ (Fintype.card B : ℝ)/2 := by
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  let b := Fintype.card B
  obtain ⟨u,hu⟩ := far e (evaluate S) (2*b/k+1)
    (by rw [mul_comm _ k]; exact lt_of_le_of_lt (by unfold b; omega) (Nat.lt_mul_div_succ _ hk'))
  refine ⟨u,fun y => ?_⟩
  let r := (agree e u (evaluate S y)).card
  have hr : r*k ≤ 2*b := (Nat.le_div_iff_mul_le hk').mp (Nat.le_of_lt_succ (hu y))
  have hr' : (r:ℝ)*k ≤ 2*b := by exact_mod_cast hr
  change a*r ≤ (b:ℝ)/2
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) r)]

/-- Finite interface, equally applicable to a deterministic incidence array. -/
theorem finite [Nonempty B] (e : B × Fin k ≃ I) (S : I → Finset V)
    (width : ∀ i, (S i).card ≤ w) (uses : ∀ v, (univ.filter fun i => v ∈ S i).card ≤ L)
    (room : Fintype.card B * 2^(k*w) ≤ N) (ind : IndependentTo S (2*d))
    (hv : Fintype.card V ≤ Fintype.card B) {a : ℝ} (ha : 1 ≤ a) (hk : 4*a ≤ k)
    {t δ : ℝ} (ht : 0 < t) (hd : k ≤ d) (hg : 0 + k*t + δ ≤ (1/2:ℝ)) {c : ℝ}
    (get : ∀ r : ℕ, δ*Real.exp (speed t*d) ≤ 54*(r+1:ℝ)^2 → c ≤ r) :
    Nonempty (Charts e S w N) ∧ ∀ H : Charts e S w N,
      Bounded H.graph (k*w*L*2^(k*w)) ∧ (⌈c⌉₊ : ℕ∞) ≤ sdpRank (table H.graph a) := by
  obtain ⟨hne,h⟩ := transfer e S width uses room
  obtain ⟨u,hu⟩ := shift e S ha hk hv
  exact ⟨hne,fun H => ⟨(h H).1,(rank e S u ind ht hd hg get).trans ((h H).2 u a (by linarith) hu)⟩⟩

/-- One bounded-degree host per order. Both LP and SDP bounds are in host vertices. -/
theorem exponential (a : ℝ) (ha : 1 ≤ a) :
    ∃ (D : ℕ) (c : ℝ), 0 < c ∧ ∃ N₀, ∀ N : ℕ, N₀ ≤ N →
      ∃ G : SimpleGraph (Fin N), Bounded G D ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ sdpRank (table G a) ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcSD G a ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcIndependentSet G a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4*a)
  have hk' : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  let L := 3*k
  let A := 1024*L^2
  let P := 3*A*2^(k*3)
  have hL : 0 < L := by unfold L; positivity
  have hA : 0 < A := by unfold A; positivity
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨c,t,δ,hc,ht,_,hg,N₀,h₀⟩ := Local.parameters (k := k) (γ := 0) (β := 1/2)
    (κ := (2*(P:ℝ))⁻¹) (by norm_num) (by positivity)
  refine ⟨k*3*L*2^(k*3),c,hc,max N₀ P,?_⟩
  intro N hN
  obtain ⟨hN,hPN⟩ := max_le_iff.mp hN
  let d := N/P
  have hd : 0 < d := Nat.div_pos hPN hP
  have hdn : N ≤ 2*P*d := by
    have h := Nat.lt_mul_div_succ N hP
    calc
      _ ≤ P*(d+1) := h.le
      _ ≤ P*(d+d) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨hkd,get⟩ := h₀ N hN d ((inv_mul_le_iff₀ (by positivity)).mpr (by exact_mod_cast hdn))
  let n := A*d
  have hn : 0 < n := Nat.mul_pos hA hd
  let : NeZero (3*n) := ⟨by positivity⟩
  obtain ⟨S,hs,hu,_,hi⟩ := regular_supply (d := d) hL hn le_rfl
  let e : Fin (3*n) × Fin k ≃ Fin (L*n) := finProdFinEquiv.trans
    (finCongr (show 3*n*k = L*n by unfold L; ring))
  have room : Fintype.card (Fin (3*n)) * 2^(k*3) ≤ N := by
    rw [Fintype.card_fin,show 3*n*2^(k*3) = P*d by unfold n P; ring]
    exact Nat.mul_div_le N P
  obtain ⟨⟨H⟩,h⟩ := finite e S (fun i => (hs i).le) (fun v => (hu v).le) room hi
    le_rfl ha hk.le ht hkd hg get
  obtain ⟨hG,hr⟩ := h H
  obtain ⟨h₁,h₂⟩ := certificates H.graph a
  exact ⟨H.graph,hG,hr,hr.trans h₁,hr.trans (h₁.trans h₂)⟩
end Stable
