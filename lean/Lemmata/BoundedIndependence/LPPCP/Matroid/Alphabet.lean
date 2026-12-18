module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Welch

/-! Large alphabets: take the graph of an evaluation word itself as the
cheap set. A single Welch system indexed by the proposed independent set
handles repeated symbols and empty coordinates with no rounding loss. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Polynomial
namespace LPPCP.Bases.RS.Large
variable {F : Type} {m k d : ℕ}

abbrev Point (F : Type) (m : ℕ) := Fin m × F

def pairs (x : Fin m → F) : Finset (Point F m) :=
  univ.map ⟨fun i => (i,x i),fun _ _ h => congrArg Prod.fst h⟩

@[simp] lemma pairs_size (x : Fin m → F) : (pairs x).card = m := by simp [pairs]

@[simp] lemma pairs_mem (x : Fin m → F) (i : Fin m) (b : F) :
    (i,b) ∈ pairs x ↔ x i = b := by
  rw [pairs,Finset.mem_map]
  change (∃ j ∈ univ, (j,x j) = (i,b)) ↔ _
  simp

variable [DecidableEq F]

lemma hits (I : Finset (Point F m)) (x : Fin m → F) :
    (I ∩ pairs x).card = (univ.filter fun i => (i,x i) ∈ I).card := by
  have he : I ∩ pairs x = (pairs x).filter (· ∈ I) := by ext; simp [and_comm]
  rw [he,pairs,filter_map,card_map]; rfl

lemma common (x y : Fin m → F) : (pairs x ∩ pairs y).card + (errors x y).card = m := by
  rw [hits]; simpa [add_comm] using agreements x y

variable [Field F] (v : Fin m ↪ F)

def center (x : Msg F k) := pairs (code v x)

theorem packing (hm : m = k+2*d) : Packing (center (k := k) v) m d := by
  refine ⟨by omega,fun _ => pairs_size _,fun i j he => ?_⟩
  have hh := common (code v i) (code v j)
  unfold center
  by_contra! h
  exact he (Subtype.ext (coincident v (msg_deg i) (msg_deg j) (by unfold code at hh h; omega)))

lemma cross (hm : m = k+2*d) (x y : Msg F k) :
    (pairs (monicWord v y) ∩ center v x).card ≤ m-d := by
  rw [inter_comm,center]
  have hh := common (code v x) (monicWord v y)
  have he : 2*d ≤ (errors (code v x) (monicWord v y)).card := by
    by_contra! h
    have hp : (X^k + y.val).degree < (↑(k+1) : WithBot ℕ) := by rw [top_deg]; exact_mod_cast Nat.lt_succ_self k
    have eq := coincident v ((msg_deg x).trans (show (k : WithBot ℕ) < ↑(k+1 : ℕ) by exact_mod_cast Nat.lt_succ_self k))
      hp (by unfold code monicWord at h; omega)
    have hx := msg_deg x; rw [eq,top_deg] at hx; exact lt_irrefl _ hx
  omega

def mat (hm : m = k+2*d) := (packing v hm).matroid

def basis (hm : m = k+2*d) (y : Msg F k) : Base (mat v hm) :=
  ⟨pairs (monicWord v y),(packing v hm).full ⟨(pairs_size _).le,fun x => cross v hm x y⟩ (pairs_size _)⟩

lemma full (hm : m = k+2*d) (B : Base (mat v hm)) : B.val.card = m :=
  (packing v hm).base_size ⟨(pairs_size _).le,fun x => cross v hm x 0⟩ (pairs_size _) B.property

/-- The only constraints of the system are indexed by members of `I`. -/
def candidate (k d : ℕ) (I : Finset (Point F m)) : Msg F k :=
  recover v (fun i : I => i.val.1) (fun i : I => i.val.2) k d

lemma violated (hm : m = k+2*d) (I : Finset (Point F m)) (hI : I.card ≤ m)
    (x : Msg F k) (hx : m-d < (I ∩ center v x).card) : candidate v k d I = x := by
  let s := (I \ center v x).image Prod.fst
  let t := univ.filter fun i => (i,code v x i) ∈ I
  have hs : s.card ≤ d := by
    apply card_image_le.trans
    have hh := card_inter_add_card_sdiff I (center v x); omega
  have ht : k+d ≤ t.card := by
    have hh : (I ∩ center v x).card = t.card := hits _ _; omega
  apply recover_correct v (fun i : I => i.val.1) (fun i : I => i.val.2) x s t hs ht
  · rintro ⟨⟨a,b⟩,hi⟩ h
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,fun hh => h ((pairs_mem _ _ _).mp hh).symm⟩)
  · intro a ha; exact ⟨⟨(a,_),(mem_filter.mp ha).2⟩,rfl,rfl⟩

theorem independence (hm : m = k+2*d) (I : Finset (Point F m)) :
    (mat v hm).Indep (I : Set (Point F m)) ↔ I.card ≤ m ∧
      (I ∩ center v (candidate v k d I)).card ≤ m-d := by
  rw [mat,(packing v hm).indep_iff]
  refine ⟨fun h => ⟨h.1,h.2 _⟩,fun h => ⟨h.1,fun x => ?_⟩⟩
  by_contra! hx; have he := h.2; rw [violated v hm I h.1 x hx] at he; exact hx.not_ge he

abbrev Free (hm : m = k+2*d) := {I : Finset (Point F m) // (mat v hm).Indep (I : Set (Point F m))}

def forget (hm : m = k+2*d) (B : Base (mat v hm)) : Free v hm := ⟨B.val,B.property.indep⟩

def payoff (hm : m = k+2*d) (x : Msg F k) (I : Free v hm) := (I.val ∩ center v x).card

lemma upper (hm : m = k+2*d) (x : Msg F k) (I : Free v hm) : payoff v hm x I ≤ m-d :=
  (((packing v hm).indep_iff).mp I.property).2 x

theorem optimum [Fintype F] (hm : m = k+2*d) (x : Msg F k) :
    (∀ I, payoff v hm x I ≤ m-d) ∧ ∃ B, payoff v hm x (forget v hm B) = m-d := by
  refine ⟨upper v hm x,?_⟩
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (show m-d ≤ (center v x).card by simp [center])
  have hj : (mat v hm).Indep (J : Set (Point F m)) := (packing v hm).indep_iff.mpr
    ⟨by omega,fun _ => (card_le_card inter_subset_left).trans hc.le⟩
  obtain ⟨B,hB,hsub⟩ := hj.exists_isBase_superset
  classical
  let C : Base (mat v hm) := ⟨B.toFinset,by simpa using hB⟩
  refine ⟨C,le_antisymm (upper v hm x _) (hc.ge.trans ?_)⟩
  apply card_le_card; intro i hi; exact mem_inter.mpr ⟨Set.mem_toFinset.mpr (hsub hi),hJ hi⟩

end LPPCP.Bases.RS.Large
