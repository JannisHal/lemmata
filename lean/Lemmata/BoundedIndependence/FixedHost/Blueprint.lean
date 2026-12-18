module

public import Lemmata.BoundedIndependence.FixedHost.Spine
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The canonical guarded construction. The only choices are enumerations
    of rows and variables. The occurrence orders come from the input. -/
namespace FixedHost.Blueprint
open Finset City
noncomputable section
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]
    (A : Ordered V J) (p : ℕ)

abbrev cities := City A.vars p

def circle (I : Type) [DecidableEq I] [Fintype I] : Spine (univ : Finset I).toList :=
  Spine.ofList (nodup_toList _)

def wire (v : V) := Spine.ofList (A.unique v)

def index (j : J) (i : V) : ↥(A.vars j) :=
  if hi : i ∈ A.vars j then ⟨i,hi⟩ else ⟨_,(A.used j).choose_spec⟩

omit [Fintype V] in
lemma index_val {j : J} {i : V} (hi : i ∈ A.vars j) :
    (index A j i).val = i := by simp [index,hi]

omit [Fintype V] in
@[simp] lemma index_coe (j : J) (i : ↥(A.vars j)) : index A j i.val = i :=
  Subtype.ext (index_val A i.property)

def point (j : J) (i : V) (k : Fin 8) : cities A p := site j (index A j i) k

def contacts (j : J) (k : Fin 8) : Finset (cities A p) :=
  (A.vars j).image (fun i => point A p j i k)

omit [Fintype V] in
lemma contact_iff (j : J) (k : Fin 8) (x : cities A p) :
    x ∈ contacts A p j k ↔ ∃ i : ↥(A.vars j), x = site j i k := by
  constructor
  · intro hm
    obtain ⟨i,_,he⟩ := mem_image.mp hm
    exact ⟨_,he.symm⟩
  · rintro ⟨i,rfl⟩
    exact mem_image.mpr ⟨i.val,i.property,by simp [point]⟩

omit [Fintype V] in
lemma point_inj (j : J) (k : Fin 8) :
    Set.InjOn (fun i => point A p j i k) ↑(A.vars j) := by
  intro i hi i' hi' he
  have h : index A j i = index A j i' := by simpa [point] using he
  exact (index_val A hi).symm.trans ((congrArg Subtype.val h).trans (index_val A hi'))

def startAt (v : V) : Option J → cities A p
  | none => gate (some v)
  | some j => point A p j v 7

def endAt (v : V) : Option J → cities A p
  | none => gate ((circle V).next (some v))
  | some j => point A p j v 0

def before (j : J) (v : V) := startAt A p v ((wire A v).next.symm (some j))
def after (j : J) (v : V) := endAt A p v ((wire A v).next (some j))

omit [Fintype V] in
lemma occurs {v : V} {j : J} : j ∈ A.ord v ↔ v ∈ A.vars j := by
  rw [← List.mem_toFinset,A.complete,mem_filter]
  simp

omit [Fintype V] in
lemma before_out (j : J) (v : ↥(A.vars j)) (k : Fin 8) :
    before A p j v.val ≠ site j v k := by
  have hn := (wire A v.val).before_ne ((occurs A).mpr v.property)
  unfold before
  cases h : (wire A v.val).next.symm (some j) with
  | none => simp [startAt]
  | some i =>
    have hi : i ≠ j := by rintro rfl; exact hn h
    simp [startAt, point, hi]

lemma after_out (j : J) (v : ↥(A.vars j)) (k : Fin 8) :
    after A p j v.val ≠ site j v k := by
  have hn := (wire A v.val).after_ne ((occurs A).mpr v.property)
  unfold after
  cases h : (wire A v.val).next (some j) with
  | none => simp [endAt]
  | some i =>
    have hi : i ≠ j := by rintro rfl; exact hn h
    simp [endAt, point, hi]

def tile (j : J) (i : V) : Tile (cities A p) where
  pt := ⟨fun k => point A p j i k, by intro x y he; simpa [point] using he⟩
  before := before A p j (index A j i).val
  after := after A p j (index A j i).val
  cs := insert (u j) (insert (out j) (contacts A p j 2))
  ds := insert (u j) (contacts A p j 5)
  outside := before_out A p j (index A j i)
  afterOut := after_out A p j (index A j i)
  cs1 := by simp [point,contact_iff]
  cs3 := by simp [point,contact_iff]
  ds4 := by simp [point,contact_iff]
  ds6 := by simp [point,contact_iff]

def shape (j : J) : RowShape (cities A p) V (A.vars j) where
  t := tile A p j
  u := u j
  v := out j
  spare := gate none
  uOuter := {guard (some j)}
  vOuter := {guard ((circle J).next (some j))}
  cs := contacts A p j 2
  ds := contacts A p j 5
  u_ne := by simp
  c_inj := point_inj A p j 2
  d_inj := point_inj A p j 5
  contactsC := rfl
  contactsD := rfl
  portC _ _ := rfl
  portD _ _ := rfl
  disj := by
    apply disjoint_left.mpr
    intro a hc hd
    obtain ⟨i,rfl⟩ := (contact_iff A p _ _ _).mp hc
    simp [contact_iff] at hd
  uSep := by simp [contact_iff]
  vSep := by simp [contact_iff]
  ou := by simp [contact_iff]
  ov := by simp [contact_iff]
  ocap := by simp
  extra := by simp [tile,point]

lemma cable_aux (v : V) (a : Option J) (l : List J)
    (hs : ∀ j ∈ l, v ∈ A.vars j) (hf : Follows (wire A v).next a l) :
    Cable (fun j => (shape A p j).t v)
      (startAt A p v a, endAt A p v ((wire A v).next a)) l
      (startAt A p v ((wire A v).next.symm none), endAt A p v none) := by
  induction l generalizing a with
  | nil =>
    have he : (wire A v).next a = none := hf
    have ha := (wire A v).next.symm_apply_apply a
    rw [he] at ha
    simp [Cable,ha,he]
  | cons j l ih =>
    obtain ⟨ha,hf'⟩ := hf
    have hv := index_val A (hs j List.mem_cons_self)
    have he := (wire A v).next.symm_apply_apply a
    rw [ha] at he
    have ht := ih (some j) (fun i hi => hs i (List.mem_cons_of_mem _ hi)) hf'
    constructor
    · change (_,_) = (before A p j (index A j v).val, point A p j v 0)
      rw [hv,before,he,ha]
      rfl
    · change Cable _ (point A p j v 7, after A p j (index A j v).val) l _
      rw [hv]
      exact ht

lemma linked (v : V) :
    ∃ a z, Cable (fun j => (shape A p j).t v) a (A.ord v) z :=
  ⟨_,_,cable_aux A p v none _ (fun _ hj => (occurs A).mp hj) (wire A v).follows⟩

end
end FixedHost.Blueprint
