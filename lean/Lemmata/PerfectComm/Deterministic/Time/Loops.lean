module

public import Lemmata.PerfectComm.Deterministic.Time.Arithmetic

@[expose] public section

/-! Mapping tables and iterating a single uniform transition. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

theorem Run.each_codes {A B : Type} [Codec A] [Codec B]
    {p : Prog} {e : Word} {L : List A} {F : A → B} {a b : ℕ}
    (source : Fits (Word.pair e (enc L)) a)
    (body : ∀ x ∈ L, Run p (Word.pair e (enc x)) (enc (F x)) b) :
    Run (.each p) (Word.pair e (enc L)) (enc (L.map F)) (fee (a+b)) := by
  let G := fun x => p.eval (Word.pair e x)
  have eq : (L.map F).map enc = (L.map enc).map G := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left (fun x hx => (body x hx).eval.symm)
  rw [Codec.enc_list,Codec.enc_list,eq]
  apply Run.each source _ le_rfl
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  unfold G
  rw [(body x hx).eval]
  exact body x hx

theorem Known.map {L : ∀ i, List (α i)} (h : Known s L) (F : ∀ i, α i → β i)
    (body : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {u : ∀ j, α (f j)}, Known t u → (∀ j, u j ∈ L (f j)) →
      Known t (fun j => F (f j) (u j))) :
    Known s (fun i => (L i).map (F i)) := by
  let J := Σ i, {x // x ∈ L i}
  let f : J → I := fun j => j.1
  let v : ∀ j : J, α (f j) := fun j => j.2.val
  obtain ⟨c,hc⟩ := h.short
  have bound : Short (s.along f) v :=
    ⟨c,fun j => Fits.mem_frame (L:=(L (f j)).map enc) (hc (f j))
      (List.mem_map_of_mem j.2.property)⟩
  let t := s.over f (fun j => enc (v j)) bound
  have r : Refines t s f := World.outer bound
  have kv : Known t v := World.localVar bound
  obtain ⟨P,d,hd⟩ := (body r kv (fun j => j.2.property)).seen
  have src := (Seen.input s).pair h.seen
  obtain ⟨m,hm⟩ := src.packed
  apply src.seq (.each P) ((Small.budget s m).add (Small.budget s d)).fee
  intro i
  exact Run.each_codes (L:=L i) (F:=F i) (hm i) (fun u hu => hd ⟨i,u,hu⟩)

/-- The clock is charged by value. For memory, only the states at which a
transition is invoked need a separate bound. -/
theorem Seen.iterate (F : I → ℕ → Word) (n : Known s a) (count : Small s a)
    (init : Seen s (fun i => F i 0))
    (size : ∃ c, ∀ i k, k < a i → Fits (F i k) (budget s c i))
    (step : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {k : J → ℕ}, Known t k → (∀ j, k j < a (f j)) →
      Seen t (fun j => F (f j) (k j)) → Seen t (fun j => F (f j) (k j+1))) :
    Seen s (fun i => F i (a i)) := by
  let J := Σ i, Fin (a i)
  let f : J → I := fun j => j.1
  let k : J → ℕ := fun j => j.2.val
  obtain ⟨c,hc⟩ := size
  have bk : Short (s.along f) k :=
    Short.nat ((count.pull (s.restrict f)).mono (fun j => j.2.isLt.le))
  have bs : Packed (s.along f) (fun j => F (f j) (k j)) :=
    ⟨c,fun j => hc _ _ j.2.isLt⟩
  have bound := Packed.pair bk bs
  let t := s.over f _ bound
  have r : Refines t s f := World.outer bound
  have env := World.localVar bound
  have kk : Known t k := env.left
  obtain ⟨P,d,hd⟩ := step r kk (fun j => j.2.isLt) env.right
  have src := (Seen.input s).pair (n.seen.pair init)
  obtain ⟨m,hm⟩ := src.packed
  apply src.seq (.loop P) (((Small.budget s m).add (Small.budget s d)).add count).fee
  intro i
  exact Run.loop (b:=budget s d i) (f:=F i) (n:=a i) (hm i) (fun k hk => hd ⟨i,k,hk⟩) le_rfl

theorem Known.iterate (F : ∀ i, ℕ → α i) (n : Known s a) (count : Small s a)
    (init : Known s (fun i => F i 0))
    (size : ∃ c, ∀ i k, k < a i → Size (F i k) (budget s c i))
    (step : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {k : J → ℕ}, Known t k → (∀ j, k j < a (f j)) →
      Known t (fun j => F (f j) (k j)) → Known t (fun j => F (f j) (k j+1))) :
    Known s (fun i => F i (a i)) :=
  Seen.iterate (fun i k => enc (F i k)) n count init size (fun {_ _ _} r {_} k l => step r k l)

theorem Known.powVar {z : I → ℝ} (h : Known s z) (n : Known s a) (count : Small s a) :
    Known s (fun i => z i ^ a i) := by
  apply Known.iterate (fun i k => z i ^ k) n count
  · simpa using Known.one s
  · obtain ⟨c,hc⟩ := h.short.bits
    obtain ⟨d,hd⟩ := ((Small.budget s c).mul count).add (Small.const _ 1)
    refine ⟨d,fun i k hk => Fits.cell (((hc i).pow k).mono ?_) (budget_pos ..)⟩
    exact (Nat.mul_le_mul_left _ hk.le).trans ((Nat.le_succ _).trans (hd i))
  · intro J t f r k _ _ prev
    exact (prev.mul (h.pull r)).congr (fun _ => (pow_succ ..).symm)

end Lemmata.PerfectComm.StabGen.Time
