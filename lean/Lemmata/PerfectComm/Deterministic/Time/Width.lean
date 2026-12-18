module

public import Lemmata.PerfectComm.Deterministic.Time.Tape

@[expose] public section

/-! The computable width is the least width admitted by the real-valued
bit certificates. This uses the reduced numerator and denominator. -/

namespace Lemmata.PerfectComm.StabGen.Time.Tape

theorem height_le {q : ℚ} {n : ℕ} : height q ≤ n ↔ Bits (q:ℝ) n := by
  rw [height,Nat.clog_le_iff_le_pow (by decide : 1 < 2),max_le_iff]
  constructor
  · rintro ⟨hp,hq⟩
    refine ⟨q.num,q.den,by exact_mod_cast q.den_nz,hp,by simpa using hq,?_⟩
    exact_mod_cast Rat.mul_den_eq_num q
  · rintro ⟨u,v,nv,hu,hv,eq⟩
    have e : q = Rat.divInt u v := by
      apply Rat.cast_injective (α:=ℝ)
      rw [Rat.cast_divInt,eq_div_iff (by exact_mod_cast nv)]
      exact eq
    obtain ⟨c,rfl,rfl⟩ := Rat.num_den_mk nv e
    have pc : 0 < c.natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul nv)
    rw [Int.natAbs_mul] at hu
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hv
    exact ⟨(Nat.le_mul_of_pos_left _ pc).trans hu,(Nat.le_mul_of_pos_left _ pc).trans hv⟩

theorem width_le {u : Tape} {n : ℕ} : width u ≤ n ↔ Fits (read u) n := by
  have aux (w : Tape) (a : ℕ) :
      w.foldr (fun q b => max (height q) b) a ≤ n ↔ a ≤ n ∧ ∀ x ∈ w, height x ≤ n := by
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.foldr_cons,max_le_iff,ih,List.forall_mem_cons]
      tauto
  rw [width,aux,Fits,read,List.length_map]
  simp [height_le]

theorem fits_width (u : Tape) : Fits (read u) (width u) := width_le.mp le_rfl

end Lemmata.PerfectComm.StabGen.Time.Tape
