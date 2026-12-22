module

public import Lemmata.TspBounds.Weighted.Uniform
public import Lemmata.TspBounds.Weighted.Volume
public import Lemmata.TspBounds.Weighted.Mixing

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Simultaneous selection of a connected sparse wiring, a clean
distribution with uniform local twists, and a hard affine distribution. -/
noncomputable section
namespace TspWeighted
open Finset TspCount Filter
open FixedHost.Rank (Cube IndependentTo UniformTo translate translate_uniform)
open scoped BigOperators
variable {l n d K : ℕ}

def embed (c : Color) : Fin n ↪ Name n := ⟨fun i => (c,i), fun _ _ h => congrArg Prod.snd h⟩

lemma exposes (l : ℕ) (hn : 0 < n) :
    Exposes n (label (l := l) (n := n)) := by
  have h (c : Color) : Exposes n (fun σ : Equiv.Perm (Fin n) => fun i => embed c (σ.symm i)) := by
    intro S B
    refine le_trans ?_ (TspCount.perm hn (Fintype.card_fin n).ge (embed c) S B)
    apply le_of_eq
    exact Fintype.expect_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)
  have hs (c : Color) : Exposes n (fun σ : Shuffles l n => fun r : Row l n =>
      embed c ((σ r.1).symm r.2)) :=
    TspCount.independent (w := fun (_ : Level l) (π : Equiv.Perm (Fin n)) i => embed c (π.symm i)) (fun _ => h c)
  exact (TspCount.independent (w := fun c (σ : Shuffles l n) (r : Row l n) =>
    embed c ((σ r.1).symm r.2)) hs).map (Equiv.prodComm (Row l n) Color).toEmbedding

lemma codes (hn : 0 < n) (hd : multiplier (9*l)*d ≤ n) (hd' : d ≤ n) :
    ∃ S : Code l n, IndependentTo S (2*d) := by
  let Ω := Port (Switch l n) → Equiv.Perm (Fin n)
  let a : Fin n := ⟨0,hn⟩
  let w (σ : Ω) (z : Port (Switch l n)) := embed z.2 (σ z a)
  have he : Exposes n w := by
    let e : Port (Switch l n) ↪ Port (Switch l n) × Fin n :=
      ⟨fun z => (z,a),fun _ _ h => congrArg Prod.fst h⟩
    exact (TspCount.independent
      (w := fun (z : Port (Switch l n)) (π : Equiv.Perm (Fin n)) i => embed z.2 (π i))
      (fun z => TspCount.perm hn (Fintype.card_fin n).ge (embed z.2))).map e
  have hs : ∀ σ, Separate (w σ) := fun _ _ _ _ h => congrArg Prod.fst h
  obtain ⟨σ,_,hi,_⟩ := TspCount.supply he hn (switch_card l n) (name_card n) hd hd' hs
    (fun _ => 0) (by simp) (by norm_num) 0
  exact ⟨labels (w σ),hi⟩

structure Layout (n d K : ℕ) where
  w : Wiring blocks n
  S : Code blocks n
  t : Twists blocks n
  joined : Connected w
  sparse : small (label w) K ≤ allowance (6*blocks) K
  clean : Nonempty (Clean w)
  yes : UniformTo (fun y : Clean w => twist y.val) (2*d)
  no : UniformTo (translate S t) (2*d)
  hard : ∀ v, expensive w (translate S t v)

def budget : ℕ := multiplier (6*blocks)*loss blocks + multiplier (9*blocks) + 1

theorem layouts (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, budget*d ≤ n → Nonempty (Layout n d K) := by
  filter_upwards [expected_fraction,eventually_gt_atTop (8:ℕ)] with n he hn d hd
  rw [budget,add_mul,add_mul,mul_assoc,one_mul] at hd
  have hp : 0 < n := by omega
  obtain ⟨S,hS⟩ := codes (l := blocks) (d := d) hp (by omega) (by omega)
  let f (w : Wiring blocks n) := fraction w S + penalty w
  have hf : (𝔼 w, f w) < 1/4 := by
    unfold f
    rw [expect_add_distrib]
    linarith [he S,penalty_bound (l := blocks) (by decide) hn]
  have ha : multiplier (6*blocks)*(loss blocks*d) ≤ n := by omega
  have hm : 0 < multiplier (6*blocks) := by unfold multiplier blocks; positivity
  obtain ⟨w,hw,hi,hs⟩ := TspCount.supply (exposes blocks hp) hp (row_card blocks n)
    (name_card n) ha ((Nat.le_mul_of_pos_left _ hm).trans ha) separate f
    (fun w => add_nonneg (fraction_nn w _) (penalty_nn w)) hf K
  unfold f at hw
  obtain ⟨t,ht⟩ := choose_base w S (by linarith [penalty_nn w])
  rw [← mul_assoc,mul_comm 2, mul_assoc] at hi
  obtain ⟨hn',hy⟩ := uniform hi
  exact ⟨⟨w,S,t,connected w (by decide) (by linarith [fraction_nn w S]),hs,hn',hy,
    translate_uniform hS t,ht⟩⟩

end TspWeighted
