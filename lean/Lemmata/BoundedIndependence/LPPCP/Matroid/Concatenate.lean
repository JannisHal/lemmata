module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Inner
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Welch
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Decode

/-! Concatenation gives the distance and the efficient independence oracle.
The monic coset supplies hard columns, not necessarily optimizing columns.
Use a separate fixed binary translate to witness the exact optimum. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Bases.RS
variable {F : Type} [Field F] {h k m d : ℕ}

abbrev length (h k : ℕ) := 3*k*(64*h)

def prefixWord (m d : ℕ) : Cube m := fun i => decide (i.val < d)

lemma prefix_weight (hd : d ≤ m) : wt (prefixWord m d) = d := by
  let e : Fin d ↪ Fin m := Fin.castLEEmb hd
  have he : support (prefixWord m d) = univ.map e := by
    ext i; simp only [support,prefixWord,mem_filter,mem_univ,true_and,decide_eq_true_eq,Finset.mem_map]
    constructor
    · intro hi; exact ⟨⟨i.val,hi⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact j.isLt
  simp [wt_card,he]

def translate {A : Type} (a : A → Cube m) (d : ℕ) := fun x => xor (prefixWord m d) (a x)

lemma build {A : Type} [Nonempty A] {a : A → Cube m} (hd : d ≤ m)
    (ha : ∀ i j, i ≠ j → 2*(d:ℝ) ≤ dist (a i) (a j)) :
    Nonempty (Realization a (translate a d) d) := by
  have self (i) : dist (a i) (translate a d i) = d := by
    rw [← prefix_weight hd]; apply sum_congr rfl; intro j _
    simp only [translate,xor]; cases prefixWord m d j <;> cases a i j <;> rfl
  refine realize hd ha (fun i j => ?_) (fun i => ⟨i,self i⟩)
  by_cases he : i = j
  · subst j; exact (self i).ge
  have ht := dist_triangle (a i) (translate a d j) (a j)
  rw [dist_symm (translate a d j),self] at ht; linarith only [ht,ha i j he]

variable (v : Fin (3*k) ↪ F) (u : F → Cube (64*h))

def row (x : Msg F k) := join u (code v x)

def column (y : Msg F k) := join u (monicWord v y)

/-- The field enumeration used by `nearest` is independent of every objective. -/
def oracle [Fintype F] (w : Cube (length h k)) := welch v (fun i => nearest u (block w i))

variable {v u}

omit [Field F] in
lemma distance (hu : Separated u) (x y : Fin (3*k) → F) [DecidableEq F]
    (he : 2*k ≤ (errors x y).card) :
    2*(12*(h:ℝ)*k) ≤ dist (join u x) (join u y) := by
  have hl := block_charge (w := join u x) (z := join u y) (x := x) (y := y) (a := 24*(h:ℝ))
    (fun i hi => by rw [block_join,block_join]; exact hu _ _ hi)
  have he' : 2*(k:ℝ) ≤ (errors x y).card := by exact_mod_cast he
  nlinarith only [hl,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) h)]

abbrev Model (v : Fin (3*k) ↪ F) (u : F → Cube (64*h)) (d : ℕ) :=
  Realization (row v u) (translate (row v u) d) d

theorem model (v : Fin (3*k) ↪ F) (hu : Separated u) (hd : d ≤ 12*h*k) :
    Nonempty (Model v u d) := by
  classical
  have hh : 12*h*k ≤ length h k := by unfold length; nlinarith
  have hd' : (d:ℝ) ≤ 12*(h:ℝ)*k := by exact_mod_cast hd
  exact build (hd.trans hh) fun i j he => (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)).trans
    (distance hu _ _ (apart v he))

lemma columns (Q : Model v u d) (hu : Separated u) (hd : d ≤ 12*h*k) (y : Msg F k) :
    Q.M.IsBase (graph (column v u y) : Set (Ground (length h k))) := by
  classical
  have hd' : (d:ℝ) ≤ 12*(h:ℝ)*k := by exact_mod_cast hd
  have hg (x) : (d:ℝ) ≤ dist (row v u x) (column v u y) := by
    apply le_trans _ (distance hu _ _ (coset v x y)); linarith
  apply ((Q.rule _).mpr (transversal _ hg)).isBase_of_forall_insert
  intro e he hin
  have hn : e ∉ graph (column v u y) := he.2
  rw [← coe_insert,Q.rule] at hin
  have hh := hin.1; rw [card_insert_of_notMem hn,graph_card] at hh; omega

variable [Fintype F]

theorem oracle_correct (hu : Separated u) (x : Msg F k) (w : Cube (length h k))
    (hw : dist w (row v u x) < 12*(h:ℝ)*k) : oracle v u w = x := by
  classical
  let z := fun i => nearest u (block w i)
  have hl : 12*(h:ℝ)*(errors z (code v x)).card ≤ dist w (row v u x) := by
    apply block_charge; intro i hi
    rw [row,block_join]; exact le_of_not_gt fun h => hi (nearest_correct hu _ _ h)
  apply welch_correct
  have ht := lt_of_mul_lt_mul_left (hl.trans_lt hw) (by positivity)
  exact_mod_cast ht.le

/-- An exact test involving only two computed candidates, including on
non-transversals; the RHS does not quantify over messages. -/
theorem independence (Q : Model v u d) (hu : Separated u) (hd : d ≤ 12*h*k)
    (I : Finset (Ground (length h k))) :
    Q.M.Indep (I : Set (Ground (length h k))) ↔ I.card ≤ length h k ∧
      ∀ b : Bool, (I ∩ graph (row v u (oracle v u (guess I b)))).card ≤ length h k - d := by
  have hd' : (d:ℝ) ≤ 12*(h:ℝ)*k := by exact_mod_cast hd
  rw [Q.rule,decode (fun w => some (oracle v u w))
    (fun x w hw => congrArg some (oracle_correct hu x w (hw.trans_le hd')))]
  simp

end LPPCP.Bases.RS
