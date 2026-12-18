module

public import Lemmata.PerfectComm.Deterministic.Binary.Branch

@[expose] public section

/-! Composition and bounded structural recursion. The body is a single
program for every element of every reachable suffix. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem Can.follow (h : Can s x) (p : BitProg)
    (out : ∀ i, (p.execute (pack (x i))).1 = pack (u i))
    (cost : Small s.base (fun i => (p.execute (pack (x i))).2)) :
    Can s u := by
  obtain ⟨q,hq,l⟩ := h
  refine ⟨.seq q p,fun i => by simp only [BitProg.execute,pay,hq,out],?_⟩
  apply ((((l.add cost).add s.bounded).add cost).add (Small.const _ 1)).mono
  intro i
  simp only [BitProg.execute,pay,hq]
  have := p.charged (pack (x i))
  omega

def via (s : Scope I) (f : J → I) : World J where
  scale j := s.base.scale (f j)
  positive j := s.base.positive (f j)
  input _ := []
  bounded := ⟨0,fun _ => Time.Fits.nil _⟩

def extend (s : Scope I) (f : J → I) (z : J → α)
    (h : Small (via s f) (fun j => size (z j))) : Scope J where
  base := via s f
  input j := pack (s.input (f j),z j)
  bounded := ((s.bounded.reindex (t:=via s f) (f:=f) (fun _ => rfl)).add h).add
    (Small.const _ 1)

theorem extended {z : J → α} (h : Small (via s f) (fun j => size (z j))) :
    Sub (extend s f z h) s f ∧ Can (extend s f z h) z := by
  have P : Can (extend s f z h) (fun j => (s.input (f j),z j)) :=
    (source _).cast (fun _ => rfl)
  exact ⟨⟨fun _ => rfl,P.fst⟩,P.snd⟩

theorem sweep_ok (p : BitProg) (e : Cell) (F : α → β → β) (z : β)
    (L : List α) (c : ℕ)
    (body : ∀ a l, a::l <:+ L →
      let r := p.execute (pack (e,a,l.foldr F z))
      r.1 = pack (F a (l.foldr F z)) ∧ r.2 ≤ c) :
    let r := sweep p.execute e (pack z) (pack L)
    r.1 = pack (L.foldr F z) ∧ r.2 ≤ size z+1+L.length*(c+1) := by
  induction L with
  | nil => simp [sweep_nil,size]
  | cons a L ih =>
    obtain ⟨v,t⟩ := ih (fun x l sub => body x l (sub.trans (List.suffix_cons ..)))
    have hh := body a L List.suffix_rfl
    simp only [pack_pair,pack_cell] at hh
    simp only [pack_cons,sweep_node,List.foldr_cons,List.length_cons,Nat.succ_mul,v]
    exact ⟨hh.1,by have := hh.2; omega⟩

structure At (L : I → List α) where
  index : I
  item : α
  rest : List α
  mem : item::rest <:+ L index

theorem Can.foldr (h : Can s L) (init : Can s u) (F : I → α → β → β)
    (k : Small s.base a)
    (bound : ∀ i l, l <:+ L i → size (l.foldr (F i) (u i)) ≤ a i)
    (body : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f →
      ∀ (x : J → α) (l : J → List α), (∀ j, x j :: l j <:+ L (f j)) →
      Can t x → Can t (fun j => (l j).foldr (F (f j)) (u (f j))) →
      Can t (fun j => F (f j) (x j) ((l j).foldr (F (f j)) (u (f j))))) :
    Can s (fun i => (L i).foldr (F i) (u i)) := by
  let f : At L → I := At.index
  let state := fun j : At L => j.rest.foldr (F (f j)) (u (f j))
  let arg := fun j : At L => (j.item,state j)
  have length := h.bound.mono (a:=fun i => (L i).length) (fun _ => length_le_size _)
  have step : Small (via s f) (fun j => size (arg j)) := by
    apply (((h.bound.reindex (f:=f) (t:=via s f) (fun _ => rfl)).add
      (k.reindex (f:=f) (t:=via s f) (fun _ => rfl))).add (Small.const _ 1)).mono
    intro j
    rw [show arg j = (j.item,state j) from rfl,size_pair]
    exact Nat.add_le_add_right (Nat.add_le_add
      (size_mem (j.mem.subset (List.mem_cons_self ..)))
      (bound (f j) _ ((List.suffix_cons ..).trans j.mem))) _
  obtain ⟨r,H⟩ := extended (z:=arg) step
  obtain ⟨p,hp,c,hc⟩ := body r At.item At.rest At.mem H.fst H.snd
  have run (i : I) := sweep_ok p (s.input i) (F i) (u i) (L i) (budget s.base c i)
    (fun x l mem => ⟨hp ⟨i,x,l,mem⟩,hc ⟨i,x,l,mem⟩⟩)
  have E := (source s).pair (h.pair init)
  apply E.follow (.fold p) (fun i => (run i).1)
  have work := (init.bound.add (Small.const _ 1)).add
    (length.mul ((Small.budget s.base c).add (Small.const _ 1)))
  apply (((work.add E.bound).add k).add (Small.const _ 1)).mono
  intro i
  have out := (run i).1
  have time := (run i).2
  have endlen := bound i _ List.suffix_rfl
  simp only [BitProg.execute,pay,pack_pair,pack_cell,Cell.left,Cell.right,out,size]
  simp only [size] at endlen time
  omega

end Lemmata.PerfectComm.StabGen.Binary
