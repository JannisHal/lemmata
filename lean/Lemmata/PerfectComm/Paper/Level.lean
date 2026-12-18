module

public import Lemmata.PerfectComm.Paper.Holes
public import Lemmata.PerfectComm.Deterministic.High

@[expose] public section

/-! The single-level bound with an arbitrary connected core, and its three-level cost. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {D A U V : Finset α} {w : α → ℝ} {k : ℕ}

@[instance_reducible] def finiteLabels (α : Type) [Fintype α] : StabGen.Labels α where
  enc x := Time.enc (Fintype.equivFin α x)
  inj _ _ eq := (Fintype.equivFin α).injective (Time.Codec.inj eq)

lemma connected_of_hub (hub : Hub G D) : (G.induce (D : Set α)).Connected := by
  obtain ⟨r,hr,step⟩ := hub
  let u : (D : Set α) := ⟨r,hr⟩
  let F := G.induce (D : Set α)
  have go (x) : F.Reachable u x := by
    rcases step _ x.2 with eq | rx | ⟨y,hy,ry,yx⟩
    · have h : x = u := Subtype.ext eq
      rw [h]
    · exact (show F.Adj u x from rx).reachable
    · exact (show F.Adj u ⟨y,hy⟩ from ry).reachable.trans
        (show F.Adj ⟨y,hy⟩ x from yx).reachable
  have : Nonempty (D : Set α) := ⟨u⟩
  exact ⟨fun x y => (go x).symm.trans (go y)⟩

lemma level_choices (s m : ℕ) : Border.choices s m ≤ (s+1)^2 * (m+2) := by
  unfold Border.choices
  nlinarith [Nat.zero_le (s*m)]

/-- The family for Lemma level. The public labels can be any numbering of the vertices.
The bound holds for every positive integer Q. -/
theorem level [Fintype α] {Q : ℕ} (pos : 0 < Q) (no : NoOddHole G) (nn : NN w)
    (cap : Weighted.mass w univ ≤ 1) (conn : (G.induce (D : Set α)).Connected)
    (anti : Anti G D U) (touch : ∀ a ∈ A, ∃ t ∈ D, G.Adj a t)
    (dis : Disjoint A U) (cover : ∀ x ∈ U, ∃ a ∈ A, G.Adj a x) :
    ∃ L, Menu G (fun R => R ⊆ U ∧ Pack (Border.Part G w univ (1 / Q)) 3 R)
      U ((A.card+1)^2 * (Q+2)) L := by
  let := finiteLabels α
  have f : Boundary G D A U := ⟨Core.excludes_of_connected no conn,anti,touch,dis,cover⟩
  have bound : Weighted.mass w univ ≤ Q * (1 / (Q:ℝ)) := cap.trans_eq (by field_simp)
  exact ⟨_,(Border.level_count nn (by positivity) bound f (subset_univ _) (subset_univ _)).restrict
    le_rfl (level_choices ..)⟩

def H (e k : ℕ) := 7*e + 7*Nat.clog 2 (k+1) + 3*k + 3

theorem high_choices (e : ℕ) (hk : 1 ≤ k) :
    1 + (k*2^e) * (Border.choices (k*2^e) (2^k))^3 ≤ 2^H e k := by
  let r := k*2^e
  let m := 2^k
  have rm : r + 1 ≤ 2^(Nat.clog 2 (k+1) + e) := by
    rw [pow_add]
    calc
      _ ≤ (k+1)*2^e := by unfold r; rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  have pm : 2 ≤ m := (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hk)
  have mm : m+2 ≤ 2^(k+1) := by rw [pow_succ]; unfold m at *; omega
  have one : 1 ≤ (Border.choices r m)^3 := Nat.one_le_pow _ _ (by unfold Border.choices; omega)
  calc
    _ ≤ (r+1) * (Border.choices r m)^3 := by rw [Nat.add_mul,one_mul,add_comm]; exact Nat.add_le_add_left one _
    _ ≤ (r+1) * ((r+1)^2 * (m+2))^3 := by gcongr; exact level_choices ..
    _ ≤ 2^(Nat.clog 2 (k+1) + e) * ((2^(Nat.clog 2 (k+1) + e))^2 * 2^(k+1))^3 := by gcongr
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
      congr 1
      unfold H
      omega

end Lemmata.PerfectComm.Paper
