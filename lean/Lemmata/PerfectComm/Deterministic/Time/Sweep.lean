module

public import Lemmata.PerfectComm.Deterministic.Time.Slot

@[expose] public section

/-! Sweeping the colors. The mathematical routine uses a total function
on natural numbers for the history. It suffices to retain its restriction
to the m available colors, even during intermediate iterations. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted

abbrev Report (A : Type) (m : ℕ) := Logbook A × (Fin m → Finset A)

variable {A : Type} [Fintype A] [Codec A]

def record (m : ℕ) (U : Finset A) (v : Logbook A × (ℕ → Finset A)) :
    Tree A (Report A m) := .done U (v.1,hist m v.2)

def sweep (c : Slot) (G : SimpleGraph A) (f : Bool) (V X : Finset A)
    (L : Finset (Finset A)) (μ ν : A → ℝ) (q : ℝ) (R : A → Finset ℕ) (i : ℕ) :=
  (Sweep.run c G f V X L μ ν q R i).bind (record c.m)

def next (c : Slot) (G : SimpleGraph A) (f : Bool) (X : Finset A)
    (L : Finset (Finset A)) (μ ν : A → ℝ) (q : ℝ) (R : A → Finset ℕ) (i : ℕ)
    (W : Finset A) (r : Report A c.m) :=
  let u := retrieve r.2
  let z := Sweep.weights (color G f) ν q R u i
  (c.run (color G f) f W X (Sweep.members R i) L μ z).bind fun U a =>
    record c.m U ((f,a.1)::r.1,Sweep.extend u i a.2)

variable (c : Slot) (G : SimpleGraph A) (f : Bool) (V X : Finset A)
    (L : Finset (Finset A)) (μ ν : A → ℝ) (q : ℝ) (R : A → Finset ℕ)

theorem sweep_eq {i : ℕ} (hi : i < c.m) :
    sweep c G f V X L μ ν q R (i+1) =
      (sweep c G f V X L μ ν q R i).bind (next c G f X L μ ν q R i) := by
  rw [sweep,Sweep.run,sweep,Tree.bind_assoc,Tree.bind_assoc]
  apply Tree.bind_congr
  intro e _
  let u := e.2.2.2
  have eq (j : ℕ) (hj : j < c.m) : retrieve (hist c.m u) j = u j := by
    simp [retrieve,hj,hist]
  have weights : Sweep.weights (color G f) ν q R (retrieve (hist c.m u)) i =
      Sweep.weights (color G f) ν q R u i := by
    unfold Sweep.weights
    rw [Sweep.same (fun j hj => eq j (hj.trans hi))]
  have ext (Y : Finset A) :
      hist c.m (Sweep.extend u i Y) = hist c.m (Sweep.extend (retrieve (hist c.m u)) i Y) := by
    funext j
    simp only [hist,Sweep.extend,eq _ j.isLt]
  dsimp only [record,Tree.bind,next]
  rw [Tree.bind_assoc]
  unfold u at weights ext
  rw [weights]
  apply Tree.bind_congr
  intro x _
  simp only [record,Tree.bind,ext]

theorem sweep_nodes (k : ℕ) :
    (sweep c G f V X L μ ν q R k).nodes = (Sweep.run c G f V X L μ ν q R k).nodes :=
  Tree.nodes_map (Sweep.run c G f V X L μ ν q R k) (fun _ x => (x.1,hist c.m x.2))

theorem sweep_mono : Monotone fun k => (sweep c G f V X L μ ν q R k).nodes := by
  apply monotone_nat_of_le_succ
  intro k
  rw [sweep_nodes,sweep_nodes,Sweep.run.eq_2]
  exact Tree.nodes_le_bind ..

theorem run_length (k : ℕ) {x : List ℕ × Tree.Leaf A (Logbook A × (ℕ → Finset A))}
    (hx : x ∈ (Sweep.run c G f V X L μ ν q R k).tips) : x.2.2.1.length = k := by
  induction k generalizing x with
  | zero =>
    rw [Sweep.run,Tree.tips,mem_singleton] at hx
    rw [hx]; rfl
  | succ k ih =>
    rw [Sweep.run] at hx
    obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
    obtain ⟨u,_,v,hv,rfl⟩ := Tree.tip_bind hw
    rw [Tree.tips,mem_singleton] at hv
    rw [hv]
    exact congrArg Nat.succ (ih he)

theorem sweep_length (k : ℕ) {x : List ℕ × Tree.Leaf A (Report A c.m)}
    (hx : x ∈ (sweep c G f V X L μ ν q R k).tips) : x.2.2.1.length = k := by
  obtain ⟨e,he,w,hw,rfl⟩ := Tree.tip_bind hx
  rw [record,Tree.tips,mem_singleton] at hw
  rw [hw]
  exact run_length _ _ _ _ _ _ _ _ _ _ _ he

theorem sweep_out :
    ((sweep c G f V X L μ ν q R c.m).bind fun W r => Tree.done W r.1) =
      ((Sweep.run c G f V X L μ ν q R c.m).bind fun W r => Tree.done W r.1) := by
  rw [sweep,Tree.bind_assoc]
  rfl

end Lemmata.PerfectComm.StabGen.Time
end


noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

open Lemmata.PerfectComm Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable [∀ i, Fintype (α i)] {G : ∀ i, SimpleGraph (α i)}
  {U V X Y Z D : ∀ i, Finset (α i)} {L : ∀ i, Finset (Finset (α i))}
  {v₁ v₂ v₃ : ∀ i, α i} {μ ν : ∀ i, α i → ℝ} {r z : I → ℝ} {e : I → Bool}
variable {l : ∀ i, Logbook (α i)} {δ : ∀ i, α i → ℕ} {R : ∀ i, α i → Finset ℕ}
variable {C : I → Slot} {P : I → Plan}

theorem Access.sweepNext (g : Access s G) (c : SlotClock s α C) (b : Known s e)
    (x : Known s X) (l : Known s L) (h : Known s μ) (p : Known s ν) (q : Known s r)
    (k : Known s R) (n : Known s a) (lt : ∀ i, a i < (C i).m) (y : Known s V)
    {Z : ∀ i, Report (α i) (C i).m} (z : Known s Z) :
    Prepared s (fun i => next (C i) (G i) (e i) (X i) (L i) (μ i) (ν i) (r i)
      (R i) (a i) (V i) (Z i)) := by
  have F := g.color b
  have H := z.snd.congr (fun _ => (hist_retrieve _).symm)
  have W := F.weights H n (c.tm.mono (fun i => (lt i).le)) (fun i => (lt i).le) p q k
  unfold next
  dsimp only
  apply (F.slot c b y x (k.members n) l h W).bind
  intro J t f d u m _
  have K := (H.pull d).histExtend (n.pull d) m.snd.snd.snd
  exact Prepared.done m.snd.fst ((((b.pull d).pair m.snd.snd.fst).cons (z.fst.pull d)).pair K)

theorem Access.sweep (g : Access s G) (c : SlotClock s α C) (b : Known s e)
    (v : Known s V) (x : Known s X) (l : Known s L) (h : Known s μ) (p : Known s ν)
    (q : Known s r) (k : Known s R)
    (few : Few s (fun i => Time.sweep (C i) (G i) (e i) (V i) (X i) (L i) (μ i) (ν i) (r i)
      (R i) (C i).m)) :
    Prepared s (fun i => Time.sweep (C i) (G i) (e i) (V i) (X i) (L i) (μ i) (ν i) (r i)
      (R i) (C i).m) := by
  have U := c.km.univFin c.tm
  obtain ⟨d,hd⟩ := g.verts.short
  obtain ⟨e',he⟩ := U.short
  have B := Small.budget s d
  have one := Small.const s 1
  have M := U.bound.mul ((((Small.budget s e').add (B.mul (B.add one))).add one).add one)
  have size := ((c.tm.logWidth B).add M).add one
  let S := fun i => Time.sweep (C i) (G i) (e i) (V i) (X i) (L i) (μ i) (ν i) (r i) (R i)
  apply Prepared.iterate g.verts S c.km c.tm few (fun _ => sweep_mono ..) size
  · intro i j hj u hu
    have le := (sweep_length _ _ _ _ _ _ _ _ _ _ _ hu).le.trans hj.le
    exact Size.pair (Size.log (hd i) le) (Size.funBound (he i) (fun _ => Size.univ (hd i) _))
  · exact Prepared.done v ((Known.nil _ _).pair (U.constant (Known.empty s α)))
  · intro J t f u j n lt prev _
    apply Prepared.congr (T:=fun a => (S (f a) (j a)).bind
      (next (C (f a)) (G (f a)) (e (f a)) (X (f a)) (L (f a)) (μ (f a)) (ν (f a))
        (r (f a)) (R (f a)) (j a))) _ (fun a => (sweep_eq _ _ _ _ _ _ _ _ _ _ (lt a)).symm)
    apply prev.bind
    intro K w i d z m _
    have E := d.trans u
    exact (g.pull E).sweepNext (c.pull E) (b.pull E) (x.pull E) (l.pull E)
      (h.pull E) (p.pull E) (q.pull E) (k.pull E) (n.pull d) (fun _ => lt _) m.snd.fst m.snd.snd

end Lemmata.PerfectComm.StabGen.Time
