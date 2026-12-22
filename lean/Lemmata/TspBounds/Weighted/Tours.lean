module

public import Lemmata.TspBounds.Weighted.Metric
public import Lemmata.TspBounds.Weighted.Components
public import Lemmata.TspBounds.Common.Merge

@[expose] public section

namespace Lemmata.TspBounds

/-! Choose an actual cyclic order for each clean seed. The aggregate
cost bound applies on its own twist, the leg bound on every twist. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road TspCount.Merge
variable {k n : ℕ} {w : Wiring (k+1) n}

lemma wires_degree (w : Wiring (k+1) n) (i : Node (k+1) n) (r) :
    exterior (wires w) (fun _ => 1) i r ≤ 2 := by
  rw [exterior_eq,pins]
  split
  · fin_cases r <;> simp [hubPins,upper_one]
  · fin_cases r <;> simp [leafPins,atSlot,total]

theorem maximum (w : Wiring (k+1) n) (t : Twists (k+1) n) (x : City (k+1) n) :
    (physical w t).deg (fun _ => 1) x ≤ 4 := by
  obtain ⟨⟨i,r⟩,rfl⟩ := (turn (lift t)).surjective x
  rw [physical_eq,deg_change]
  let a (_ : Node (k+1) n) : Six := fun _ => 1
  let m (_ : Wire k n) := 1
  have he : (fun _ : Edge k n => 1) = counts a m := by funext e; cases e <;> rfl
  rw [he,degree]
  change 1 + 1 + exterior (outsideRoad w t) m i r ≤ 4
  rw [exterior_turn,← exterior_eq,Function.comp_apply]
  exact Nat.add_le_add_left (wires_degree w i _) 2

variable [NeZero n]

def radius : ℕ := 1500

structure Selected (y : Clean w) (C : Tour (City (k+1) n)) : Prop where
  cost : C.cost (dist w (twist y.val)) ≤ ((2*73*(9*(k+1)*n):ℕ):ℝ) + 60 * #(classes y)
  short : ∀ t x, dist w t x (C.visit x) ≤ radius

theorem select_tour (hw : Connected w) (y : Clean w) :
    ∃ C, Selected y C := by
  obtain ⟨p⟩ := orient (factor_degree y)
  let t := twist y.val
  have he (e) : dist w t ((input y).src e) ((input y).dst e) ≤ 30 :=
    (direct hw t e).trans (by exact_mod_cast (fare_bounds e).2)
  obtain ⟨C,hc,hs⟩ := merge (metric hw t) (by norm_num : (0:ℝ) ≤ 30) he (linked hw t)
    (maximum w t) (orientation_short p)
  refine ⟨C,hc.trans ?_,?_⟩
  · have hb := orientation_value p (metric hw t) (direct hw t)
    rw [factor_price] at hb
    have hn : number p.visit = #(classes y) := by
      classical
      rw [number,orientation_cells,classes]
      apply congrArg Finset.card
      ext C
      simp only [mem_image]
    rw [potential,hn,show (2:ℝ)*30=60 by norm_num]
    exact add_le_add_left hb _
  · intro s x
    have hh := hs (dist w s) 150 (metric hw s) (by norm_num) (across hw t s) x
    exact hh.trans (by norm_num [radius])

end TspWeighted
