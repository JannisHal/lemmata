module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Girth

/-! Project a retained subtour-free subgraph to weighted edges of the core.
No global contraction is needed. A path cluster pays for every missing end,
even if both ends are missing and there are internal chords. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic.Network
open Core
variable {A R : Type} [Fintype A] [Fintype R] {P : Network A R} {s : A → Bool}

structure Retained (P : Network A R) (s : A → Bool) where
  w : P.V → P.V → ℕ
  symm : ∀ i j, w i j = w j i
  binary : ∀ i j, w i j ≤ 1
  cap : ∀ i, ∑ j, w i j ≤ 2
  live : ∀ x y, 0 < w x y → (P.graph s).Adj x y
  cut : ∀ S : Finset P.V, S.Nonempty → (∃ x, x ∉ S) →
    (∑ x ∈ S, ∑ y ∈ S, w x y) + 2 ≤ 2*S.card

namespace Retained
variable (C : P.Retained s)

def loss (x : P.V) := 2 - ∑ y, C.w x y
abbrev fee (x : Core A R) := C.loss (P.atCore x)
abbrev edge (x y : Core A R) := C.w (P.atCore x) (P.atCore y)
def amount (l : Link A R) := ∑ i, C.loss (P.mid l i)
def endBit (l : Link A R) (b : Bool) := C.w (P.atCore (P.port l b)) (P.mid l (P.stop l b))

lemma total (x : P.V) : C.loss x + ∑ y, C.w x y = 2 := Nat.sub_add_cancel (C.cap x)

lemma degree (x : P.V) : C.loss x + ∑ y ∈ P.nb s x, C.w x y = 2 := by
  rw [sum_subset (subset_univ (P.nb s x)),C.total]
  intro y _ h; exact Nat.eq_zero_of_not_pos fun hy => h (C.live x y hy)

lemma balance (x : Core A R) : C.fee x + (∑ y ∈ P.base s x, C.edge x y) +
    (match P.exit x with | none => 0 | some (l,b) => C.endBit l b) = 2 := by
  have h := C.degree (P.atCore x)
  change C.fee x + ∑ y ∈ P.attach x (P.base s x), C.w (P.atCore x) y = 2 at h
  unfold attach at h; cases he : P.exit x with
  | none => rw [he] at h; simpa [sum_map,edge,atCore] using h
  | some z =>
    obtain ⟨l,b⟩ := z; rw [he] at h; dsimp only at h ⊢
    rw [sum_insert (by simp [mid]),sum_map] at h
    have hx := (P.exit_iff x l b).mp he
    simpa [edge,endBit,hx,atCore,add_assoc,add_comm,add_left_comm] using h

lemma no_island (F : P.V → Prop) (hn : ∃ x, F x) (ho : ∃ x, ¬F x)
    (hz : ∀ x, F x → C.loss x = 0) (hc : ∀ x, F x → ∀ y, 0 < C.w x y → F y) : False := by
  let S := univ.filter F
  obtain ⟨x,hx⟩ := hn; obtain ⟨y,hy⟩ := ho
  have hu := C.cut S ⟨x,by simp [S,hx]⟩ ⟨y,by simp [S,hy]⟩
  have he (a) (ha : a ∈ S) : ∑ b ∈ S, C.w a b = 2 := by
    have hf := (mem_filter.mp ha).2
    rw [sum_subset (subset_univ S)]
    · simpa [hz _ hf] using C.total a
    · intro b _ h; exact Nat.eq_zero_of_not_pos fun hb => h (mem_filter.mpr ⟨mem_univ _,hc a hf b hb⟩)
  rw [sum_const_nat he] at hu; omega

lemma paid (l : Link A R) {i : P.Ix l} : C.loss (P.mid l i) ≤ C.amount l :=
  single_le_sum (f := fun j => C.loss (P.mid l j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

def segment (P : Network A R) (l : Link A R) : Finset P.V := univ.image (P.mid l)

omit [Fintype A] [Fintype R] in
lemma mid_only {l k : Link A R} {i : P.Ix l} {j : P.Ix k} (h : (P.graph s).Adj (P.mid l i) (P.mid k j)) : k = l := by
  rcases P.mem_line.mp h with h|h|⟨_,h⟩
  · unfold left at h; split at h
    · contradiction
    · exact congrArg Sigma.fst (Sum.inr.inj h)
  · unfold right at h; split at h
    · contradiction
    · exact congrArg Sigma.fst (Sum.inr.inj h)
  · exact congrArg Sigma.fst (Sum.inr.inj h)

lemma twice (S : Finset P.V) : ∃ k, (∑ x ∈ S, ∑ y ∈ S, C.w x y) = 2*k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨k,hk⟩ := ih
    have hz : C.w x x = 0 := Nat.eq_zero_of_not_pos fun h => (C.live _ _ h).ne rfl
    have he : (∑ y ∈ S, C.w y x) = ∑ y ∈ S, C.w x y := sum_congr rfl fun y _ => C.symm y x
    refine ⟨k + ∑ y ∈ S, C.w x y,?_⟩
    simp only [sum_insert hx,sum_add_distrib,hz,he,hk]; omega

lemma end_account (l : Link A R) : ∃ k : ℕ,
    C.amount l + C.endBit l false + C.endBit l true = 2+2*k := by
  let S := segment P l
  let L := P.atCore (P.port l false)
  let U := P.atCore (P.port l true)
  have hs : S.Nonempty := ⟨P.mid l 0,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
  have hl : L ∉ S := by simp [S,segment,L,mid,atCore]
  have hu : U ∉ S := by simp [S,segment,U,mid,atCore]
  have hd : L ≠ U := by simp [L,U,atCore,P.port_ne]
  have hcut := C.cut S hs ⟨_,hl⟩
  have line (x) (hx : x ∈ S) : C.loss x + (∑ y ∈ S, C.w x y) + C.w x L + C.w x U = 2 := by
    have hall : (∑ y ∈ insert U (insert L S), C.w x y) = ∑ y, C.w x y := by
      apply sum_subset (subset_univ _)
      intro y _ hyn; apply Nat.eq_zero_of_not_pos; intro hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have he := C.live _ _ hy; apply hyn
      rcases y with y|⟨k,j⟩
      · obtain ⟨b,rfl,_⟩ := (P.line_core l i y).mp he
        cases b <;> simp [L,U]
      · have hk := mid_only (P := P) (s := s) (i := i) (j := j) he
        subst k; exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
    rw [sum_insert (by simp [hu,hd.symm]),sum_insert hl] at hall
    have := C.total x; omega
  have endpoint (b : Bool) : (∑ x ∈ S, C.w x (P.atCore (P.port l b))) = C.endBit l b := by
    have hm : P.mid l (P.stop l b) ∈ S := mem_image.mpr ⟨_,mem_univ _,rfl⟩
    rw [sum_eq_single_of_mem _ hm,C.symm]; rfl
    intro x hx hn; apply Nat.eq_zero_of_not_pos; intro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,he,hc⟩ := (P.line_core ..).mp (C.live _ _ hy)
    have hb : b = c := by have := congrArg P.exit he; simpa using this
    exact hn (by rw [hb,hc])
  have ha : (∑ x ∈ S, C.loss x) = C.amount l := by
    unfold S segment; rw [sum_image]; rfl
    exact (show Function.Injective (P.mid l) from fun i j h => (P.mid_eq ..).mp h).injOn
  have h := sum_const_nat line
  unfold L U at h
  obtain ⟨k,hk⟩ := C.twice S
  simp only [sum_add_distrib,ha,endpoint] at h
  exact ⟨S.card-k-1,by omega⟩

lemma end_payment (l : Link A R) : 2 ≤ C.amount l + C.endBit l false + C.endBit l true := by
  obtain ⟨_,h⟩ := C.end_account l; omega

lemma bit (l : Link A R) (b : Bool) : C.endBit l b ≤ 1 := C.binary ..
end Retained
end LPPCP.Graphic.Network
