module

public import Lemmata.PerfectComm.Deterministic.Certified

@[expose] public section

/-! A bounded family of public candidates for the initial weighted cut.
We use total mass 2^23, so a side of a pure pair needs mass one.
The depth of the set operations below is an absolute constant. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

def Way (G F : SimpleGraph α) : Prop := F = G ∨ F = Gᶜ

theorem Way.self (G : SimpleGraph α) : Way G G := Or.inl rfl

theorem Way.compl (h : Way G F) : Way G Fᶜ := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl (compl_compl G)

theorem Way.between (h : Way G F) (v : Way G O) : Way F O := by
  rcases h with rfl|rfl
  · exact v
  · simp only [Way,compl_compl]
    exact Or.symm v

theorem Way.no5 (h : Way G F) (g : No5 G) : No5 F := by
  rcases h with rfl|rfl
  · exact g
  · exact g.compl

def score (O : SimpleGraph α) (w : α → ℝ) (A : Finset α) (e : Bool) (x : α) : ℝ :=
  if e then deg O w A x else -deg O w A x

def upper (S : Finset α) (f : α → ℝ) (r : ℝ) := S.filter fun x => r ≤ f x
def lower (S : Finset α) (f : α → ℝ) (r : ℝ) := S.filter fun x => f x ≤ r

def bad (F : SimpleGraph α) (w : α → ℝ) (S : Finset α) (f : α → ℝ) :=
  S.filter fun x => deg F w (upper S f (f x)) x < 1

variable [Fintype α]

def cuts (F : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  let f := deg F w Y
  let R := ({900,1000,908000,Weighted.mass w Y - 454000} : Finset ℝ) ∪ univ.image f
  (R.biUnion fun r => {lower X f r,upper X f r}) ∪ univ.image (nbr F X)

def ordered (G F : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  ({true,false} : Finset Bool).biUnion fun e =>
    {bad G w X (score F w Y e),bad Gᶜ w X (score F w Y e)}

def grow (G : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  insert (X \ Y) (cuts G w X Y ∪ cuts Gᶜ w X Y ∪ ordered G G w X Y ∪ ordered G Gᶜ w X Y)

def pool (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) : ℕ → Finset (Finset α)
  | 0 => insert V (univ.image fun x => {x})
  | k+1 =>
    let L := pool G w V k
    L ∪ (L ×ˢ L).biUnion (fun t => grow G w t.1 t.2)

def Form (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (k : ℕ) (X : Finset α) :=
  X ∈ pool G w V k

namespace Form

theorem start (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) : Form G w V 0 V :=
  mem_insert_self ..

theorem atom (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) (x : α) : Form G w V 0 {x} :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

theorem mono (u : Form G w V m X) (h : m ≤ n) : Form G w V n X := by
  induction n,h using Nat.le_induction with
  | base => exact u
  | succ i _ ih => exact mem_union.mpr (.inl ih)

theorem step (u : Form G w V m X) (v : Form G w V n Y) (h : Z ∈ grow G w X Y) :
    Form G w V (max m n+1) Z := mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨(X,Y),mem_product.mpr ⟨u.mono (le_max_left ..),v.mono (le_max_right ..)⟩,h⟩))

theorem diff (u : Form G w V m X) (v : Form G w V n Y) :
    Form G w V (max m n+1) (X \ Y) := u.step v (mem_insert_self ..)

theorem cut (u : Form G w V m X) (v : Form G w V n Y) (o : Way G F)
    (h : Z ∈ cuts F w X Y) : Form G w V (max m n+1) Z := by
  apply u.step v
  rcases o with rfl|rfl <;> simp only [grow,mem_insert,mem_union] <;> tauto

theorem nbrs (u : Form G w V m X) (o : Way G F) (x : α) : Form G w V (m+1) (nbr F X x) := by
  have h := u.cut u o (Z:=nbr F X x) (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ _))))
  rwa [max_self] at h

theorem low (u : Form G w V m X) (v : Form G w V n Y) (o : Way G F)
    (h : a ∈ ({900,1000,908000,Weighted.mass w Y - 454000} : Finset ℝ)) :
    Form G w V (max m n+1) (lower X (deg F w Y) a) :=
  u.cut v o (mem_union.mpr (.inl (mem_biUnion.mpr ⟨a,mem_union.mpr (.inl h),mem_insert_self ..⟩)))

theorem past (u : Form G w V m X) (v : Form G w V n Y) (o : Way G F) (x : α) :
    Form G w V (max m n+1) (lower X (deg F w Y) (deg F w Y x)) :=
  u.cut v o (mem_union.mpr (.inl (mem_biUnion.mpr ⟨_,mem_union.mpr
    (.inr (mem_image_of_mem _ (mem_univ x))),mem_insert_self ..⟩)))

theorem future (u : Form G w V m X) (v : Form G w V n Y) (o : Way G F) (x : α) :
    Form G w V (max m n+1) (upper X (deg F w Y) (deg F w Y x)) :=
  u.cut v o (mem_union.mpr (.inl (mem_biUnion.mpr ⟨_,mem_union.mpr
    (.inr (mem_image_of_mem _ (mem_univ x))),mem_insert_of_mem (mem_singleton_self _)⟩)))

theorem rare (u : Form G w V m X) (v : Form G w V n Y) (g : Way G F) (o : Way G O)
    (e : Bool) : Form G w V (max m n+1) (bad F w X (score O w Y e)) := by
  have h : bad F w X (score O w Y e) ∈ ordered G O w X Y := by
    refine mem_biUnion.mpr ⟨e,by cases e <;> simp,?_⟩
    rcases g with rfl|rfl <;> simp
  apply u.step v
  rcases o with rfl|rfl <;> simp only [grow,mem_insert,mem_union] <;> tauto

/-- The extra threshold constants in the implementation are optional.
Every nonempty lower section is obtained by cutting at an attained value. -/
theorem trim (u : Form G w V m X) (v : Form G w V n Y) (o : Way G F) (a : ℝ) :
    Form G w V (max m n+1) (lower X (deg F w Y) a) := by
  let L := lower X (deg F w Y) a
  by_cases e : L.Nonempty
  · obtain ⟨x,hx,top⟩ := L.exists_max_image (deg F w Y) e
    have eq : L = lower X (deg F w Y) (deg F w Y x) := by
      ext z
      exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,top z h⟩,
        fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,
          (mem_filter.mp h).2.trans (mem_filter.mp hx).2⟩⟩
    change Form G w V _ L
    rw [eq]
    exact u.past v o x
  · have eq : L = X \ X := (not_nonempty_iff_eq_empty.mp e).trans (by simp)
    change Form G w V _ L
    rw [eq]
    exact (u.diff u).mono (by omega)

end Form

attribute [irreducible] Form
end Lemmata.PerfectComm.StabGen.Sharp
