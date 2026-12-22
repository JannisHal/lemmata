module

public import Lemmata.TspBounds.Diamond.Lower
public import Lemmata.TspBounds.Diamond.Upper

/-! Diamond replacement in ordinary graphic TSP. The two order optima use
the entry's `optimum` with arbitrary labelings. No XOR hardness assumption,
complexity-theoretic claim or external computational formalization is needed. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open SimpleGraph Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

/-- `Plan` uses a four-vertex diamond at precisely the degree-two vertices,
leaving all degree-three vertices alone. `extra` counts the even/even sites. -/
def Reduction : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → (∀ i, DegreeAt G i 2 ∨ DegreeAt G i 3) →
    ∃ P : Stretch V, Plan G P ∧
      let H := P.graph G true
      let D := (twos G).card
      Fintype.card P.City = Fintype.card V + 3*D ∧ H.Connected ∧ Cubic H ∧
      ((∀ e, ¬ G.IsBridge e) → ∀ e, ¬ H.IsBridge e) ∧
      (∀ {y} (q : H.Walk y y), Spans q →
        ∃ p : G.Walk y.1 y.1, Spans p ∧ p.length + 3*D ≤ q.length) ∧
      (∀ {x} (p : G.Walk x x), Spans p →
        ∃ q : H.Walk (P.start x) (P.start x), Spans q ∧
          q.length = p.length + 3*D + extra G (mult p)) ∧
      ∀ {n m : ℕ} (e : Fin n ≃ V) (f : Fin m ≃ P.City),
        value G e + 3*D ≤ value H f ∧
        ∀ {x} (p : G.Walk x x), Spans p →
          value H f ≤ (p.length : ℝ) + 3*D + extra G (mult p)

theorem transfer : Reduction := by
  intro V _ _ G hc hd
  obtain ⟨P,s⟩ := plan G
  have hH : (P.graph G true).Connected := P.connected hc
  refine ⟨P,s,s.size,hH,s.cubic hd,s.no_bridge hc,fun {_} q hq => contract s q hq,
    fun {_} p hp => expand s p hp,?_⟩
  intro n m e f
  constructor
  · obtain ⟨y,q,hq,eq⟩ := realize hH f
    obtain ⟨p,hp,h⟩ := contract s q hq
    rw [← eq]
    exact (add_le_add_left (shortcut hc e p hp) _).trans (by exact_mod_cast h)
  · intro x p hp
    obtain ⟨q,hq,h⟩ := expand s p hp
    apply (shortcut hH f q hq).trans
    rw [h]
    push_cast
    exact le_rfl

/-- Gap arithmetic only. The final inequality allows perturbations on both
sides, after the approximation factor has been fixed. -/
def Threshold : Prop :=
  (∀ B N g : ℝ, 0 < B → 0 ≤ N → N ≤ B → 0 ≤ g →
    4/7 * (g/B) ≤ (g/B) / (1 + 3*N/(4*B))) ∧
  (1 + (4:ℝ)/7 * (1421/246104) = 61729/61526) ∧
  ∀ ρ : ℝ, 1 ≤ ρ → ρ < 61729/61526 → ∃ δ : ℝ, 0 < δ ∧
    ∀ J m : ℝ, 0 < m → 2842*J = 27921*m →
      let N := 8*(J+m)
      let D := 2*(J+m)
      ρ*(N + 3*D + δ*m) < N + 3*D + m/2 - δ*m

theorem threshold : Threshold := by
  refine ⟨?_,by norm_num,?_⟩
  · intro B N g hb hn hnb hg
    have bound : 3*N/(4*B) ≤ 3/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    apply (le_div_iff₀ (by positivity)).mpr
    have pos : 0 ≤ g/B := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right bound pos]
  · intro ρ _ hr
    let δ := 61729/61526 - ρ
    have hd : 0 < δ := sub_pos.mpr hr
    refine ⟨δ,hd,?_⟩
    intro J m hm hj
    have cost : 8*(J+m) + 3*(2*(J+m)) = 30763/203*m := by linarith
    have strict : ρ*(30763/203+δ) < 30763/203 + 1/2 - δ := by
      have aux := mul_lt_mul_of_pos_right (show ρ < 2 by linarith) hd
      unfold δ at *
      linarith
    dsimp only
    rw [cost]
    linarith only [mul_lt_mul_of_pos_right strict hm]

end Lemmata.TspBounds.Diamond
