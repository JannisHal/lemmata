module

public import Lemmata.PerfectComm.Separator.Holes
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S02.Thm_2_1
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HoleMinusVertexPath
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.HoleArithmetic

/-! A local criterion for adjoining many vertices at once. The only external graph
lemma used here is the Roussel–Rubio lemma, CRST 2.1. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
open Classical Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT
open Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
open PathBasics HoleBasics HoleMinusVertexPath
variable {V : Type} {G : SimpleGraph V} {s : Set V}

/-- Two positive and two negative adjacency requirements can be realized
in a stable set of old vertices. -/
def Mimics (G : SimpleGraph V) (old : Set V) :=
  ∀ i ∉ old, ∃ T ⊆ old, Stable G T ∧ ∀ x y z w,
    G.Adj i x → G.Adj i y → z ≠ i → w ≠ i → ¬G.Adj i z → ¬G.Adj i w →
    ∃ a ∈ T, G.Adj a x ∧ G.Adj a y ∧ ¬G.Adj a z ∧ ¬G.Adj a w

def EvenOn (G : SimpleGraph V) (s : Set V) :=
  ∀ c : List V, IsHoleList G c → (∀ v ∈ c, v ∈ s) → Even c.length

def restrictTo (G : SimpleGraph V) (s : Set V) : SimpleGraph V where
  Adj x y := x ∈ s ∧ y ∈ s ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

lemma restrict_berge (p : EvenOn G s) (q : EvenOn Gᶜ s) : Berge (restrictTo G s) := by
  constructor
  · intro c hc
    have sub (x) (hx : x ∈ c) : x ∈ s := by
      obtain ⟨r,h⟩ := HoleArithmetic.exists_rotate_head hx
      have a := isHoleList_rotate hc r
      have := a.1
      rw [← h (by omega)]
      exact ((a.2.2 0 1 (by omega) (by omega)).mpr (.inl (by rw [Nat.mod_eq_of_lt (by omega)]))).1
    refine p c ⟨hc.1,hc.2.1,fun i j hi hj => ?_⟩ sub
    rw [← hc.2.2 i j hi hj]
    exact ⟨fun e => ⟨sub _ (List.getElem_mem hi),sub _ (List.getElem_mem hj),e⟩,fun e => e.2.2⟩
  · intro c hc
    have sub (x) (hx : x ∈ c) : x ∈ s := by
      obtain ⟨r,h⟩ := HoleArithmetic.exists_rotate_head hx
      have a := isHoleList_rotate hc r
      have hl := a.1
      rw [← h (by omega)]
      by_contra no
      have e := (a.2.2 0 2 (by omega) (by omega)).mp
        ⟨hole_ne_of_ne_index a _ _ (by decide),fun he => no he.1⟩
      rw [Nat.mod_eq_of_lt (show 0+1 < _ from by omega),Nat.mod_eq_of_lt (show 2+1 < _ from by omega)] at e
      omega
    refine q c ⟨hc.1,hc.2.1,fun i j hi hj => ?_⟩ sub
    rw [← hc.2.2 i j hi hj,SimpleGraph.compl_adj,SimpleGraph.compl_adj]
    exact and_congr_right fun _ => not_congr ⟨fun e => ⟨sub _ (List.getElem_mem hi),
      sub _ (List.getElem_mem hj),e⟩,fun e => e.2.2⟩

lemma rr_contradiction [Finite V] (bg : Berge G) {p : List V} {x y : V}
    (hp : IsPathFrom G p x y) (pl : 4 ≤ p.length) (po : Odd (pathLength p))
    {T : Set V} (st : Stable G T) (ends : ∀ a ∈ T, G.Adj a x ∧ G.Adj a y ∧ ¬G.Adj a p[1])
    (miss : ∀ z ∈ Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT.interior p, ∃ a ∈ T, ¬G.Adj a z) : False := by
  let _ := Fintype.ofFinite V
  have anti : AnticonnectedSet G T := by
    intro a b
    by_cases h : a = b
    · subst b; exact .refl _
    exact SimpleGraph.Adj.reachable (show (Gᶜ.induce T).Adj a b from
      ⟨fun e => h (Subtype.ext e),st a.property b.property⟩)
  have dis (z) (hz : z ∈ p) (zt : z ∈ T) : False := by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
    obtain ⟨e,f,_⟩ := ends _ zt
    rw [← getElem_zero_of_head? hp.2.1 (by omega)] at e
    rw [← getElem_last_of_getLast? hp.2.2 (by omega)] at f
    have := (hp.1.2.2 _ _ hj _).mp e
    have := (hp.1.2.2 _ _ hj _).mp f
    omega
  have only (z) (hz : z ∈ p) (h : VertexComplete G z T) : z = x ∨ z = y := by
    by_contra! no
    obtain ⟨a,at',e⟩ := miss _ ((mem_interior_iff_of_pathFrom hp).mpr ⟨hz,no⟩)
    exact e (h a at').symm
  rcases Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Statements.S02.SPGT.thm_2_1 G bg T anti p x y hp dis po
      (fun a ha => (ends _ ha).1.symm) (fun a ha => (ends _ ha).2.1.symm) with
    ⟨u,hu,v,hv,uv,cu,cv⟩ | ⟨_,a,ha,_,_,leap⟩ | ⟨l,c,d,cd,r,hr,ro,ri⟩
  · have xy : ¬G.Adj x y := by
      rw [← getElem_zero_of_head? hp.2.1 (by omega),← getElem_last_of_getLast? hp.2.2 (by omega)]
      exact path_ends_not_adj hp.1 (by omega)
    rcases only _ hu cu with rfl|rfl <;> rcases only _ hv cv with rfl|rfl <;>
      first | exact uv.ne rfl | exact xy uv | exact xy uv.symm
  · exact (ends a ha).2.2 ((leap.2.2.2.2.1 1 (by omega)).mpr (.inr (.inl rfl)))
  · have len : p.length = 4 := by unfold pathLength at l; omega
    have eq : p[1] = c ∧ p[2] = d := by
      rcases p with _|⟨a,_|⟨b,_|⟨e,_|⟨f,_|⟨g,r⟩⟩⟩⟩⟩ <;>
        simp only [List.length_cons,List.length_nil] at len <;> try omega
      simp [Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT.interior] at cd ⊢
      exact cd
    have adj : G.Adj c d := by rw [← eq.1,← eq.2]; exact path_adj_succ hp.1 (by omega)
    have ge : 4 ≤ r.length := by
      have ne : pathLength r ≠ 1 := fun e => (isPathFrom_ends_adj_of_length_one hr e).2 adj
      have := Nat.odd_iff.mp ro
      unfold pathLength at *; omega
    have mem := ri _ (getElem_mem_interior hr.1 (k:=2) (by omega) (by decide) ge)
    have no := (ends _ mem).2.2
    rw [eq.1] at no
    have bad : Gᶜ.Adj r[2] r[0] := ⟨path_ne_of_ne_index hr.1 _ _ (by decide),by
      rw [getElem_zero_of_head? hr.2.1]; exact no⟩
    have := (hr.1.2.2 2 0 (by omega) (by omega)).mp bad
    omega

lemma extend_even [Finite V] {old : Set V} (base : EvenOn G old) (mim : Mimics G old)
    (sub : old ⊆ s) (ih : ∀ t ⊂ s, old ⊆ t → EvenOn G t ∧ EvenOn Gᶜ t) : EvenOn G s := by
  intro l hl sl
  by_cases all : ∀ x ∈ l, x ∈ old
  · exact base _ hl all
  push Not at all
  obtain ⟨i,il,io⟩ := all
  obtain ⟨r,hr⟩ := HoleArithmetic.exists_rotate_head il
  let p := l.rotate r
  have hp : IsHoleList G p := isHoleList_rotate hl r
  have len : p.length = l.length := List.length_rotate l r
  have ls := hp.1
  rw [← len]
  by_contra bad
  have odd := Nat.not_even_iff_odd.mp bad
  have mod := Nat.odd_iff.mp odd
  have five : 5 ≤ p.length := by omega
  have head : p[0] = i := hr _
  let t := s \ {i}
  have ot : old ⊆ t := fun a ha => ⟨sub ha,fun e => io ((show a = i from e) ▸ ha)⟩
  have sm : t ⊂ s := Set.ssubset_iff_of_subset Set.sdiff_subset |>.mpr
    ⟨i,sl i il,fun h => h.2 rfl⟩
  have bg := restrict_berge (ih t sm ot).1 (ih t sm ot).2
  have pt (x) (hx : x ∈ p.tail) : x ∈ t := by
    obtain ⟨xp,h⟩ := (mem_tail_iff hp five x).mp hx
    exact ⟨sl _ (List.mem_rotate.mp xp),fun e => h ((show x = i from e).trans head.symm)⟩
  have path := isPathFrom_tail hp five
  have pl : 4 ≤ p.tail.length := by simp; omega
  have path' : IsPathFrom (restrictTo G t) p.tail p[1] p[p.length-1] := by
    refine ⟨⟨path.1.1,path.1.2.1,fun j k hj hk => ?_⟩,path.2⟩
    rw [← path.1.2.2 j k hj hk]
    exact ⟨fun e => e.2.2,fun e => ⟨pt _ (List.getElem_mem hj),pt _ (List.getElem_mem hk),e⟩⟩
  have mid (z) (hz : z ∈ Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT.interior p.tail) :
      z ≠ i ∧ ¬G.Adj i z := by
    rw [← head]
    obtain ⟨zm,ne,mx,my⟩ := (mem_interior_tail_iff hp five z).mp hz
    refine ⟨ne,fun e => ?_⟩
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem zm
    rcases (adj_head_iff hp five hk).mp e with eq|eq
    · exact mx (by subst k; rfl)
    · exact my (by subst k; rfl)
  have ix : G.Adj i p[1] := by rw [← head]; exact (adj_head_iff hp five _).mpr (.inl rfl)
  have iy : G.Adj i p[p.length-1] := by rw [← head]; exact (adj_head_iff hp five _).mpr (.inr rfl)
  obtain ⟨R,ro,st,hit⟩ := mim i io
  let T := {a ∈ R | G.Adj a p[1] ∧ G.Adj a p[p.length-1] ∧ ¬G.Adj a p.tail[1]}
  refine rr_contradiction bg path' pl (by rw [pathLength_tail hp five,Nat.odd_iff]; omega)
    (T:=T) (fun _ hx _ hy e => st hx.1 hy.1 e.2.2) ?_ ?_
  · intro a ha
    have at' := ot (ro ha.1)
    exact ⟨⟨at',pt _ (isPathFrom_ends_mem path).1,ha.2.1⟩,
      ⟨at',pt _ (isPathFrom_ends_mem path).2,ha.2.2.1⟩,fun e => ha.2.2.2 e.2.2⟩
  · intro z hz
    have h := mid _ (getElem_one_mem_interior_tail hp five)
    obtain ⟨a,ar,ax,ay,an,az⟩ := hit _ _ _ _ ix iy h.1 (mid z hz).1 h.2 (mid z hz).2
    exact ⟨a,⟨ar,ax,ay,an⟩,fun e => az e.2.2⟩

lemma extend_berge [Finite V] (base : EvenOn G s) (dual : EvenOn Gᶜ s)
    (p : Mimics G s) (q : Mimics Gᶜ s) : Berge G := by
  have both (t : Set V) (st : s ⊆ t) : EvenOn G t ∧ EvenOn Gᶜ t := by
    generalize size : t.ncard = n
    induction n using Nat.strong_induction_on generalizing t with
    | _ n ih =>
      subst n
      refine ⟨extend_even base p st (fun u h su => ih _ (Set.ncard_lt_ncard h) u su rfl),
        extend_even dual q st ?_⟩
      intro u h su
      rw [compl_compl]
      exact (ih _ (Set.ncard_lt_ncard h) u su rfl).symm
  obtain ⟨pos,neg⟩ := both Set.univ (Set.subset_univ _)
  exact ⟨fun p hp => pos p hp (by simp),fun p hp => neg p hp (by simp)⟩

end Lemmata.PerfectComm.Separator
