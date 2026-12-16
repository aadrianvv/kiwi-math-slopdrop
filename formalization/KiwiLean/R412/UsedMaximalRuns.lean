import KiwiLean.R412.UsedRunCuts

/-! The maximal live runs of a connected fine-edge union. A used
fine gap belongs to exactly one run. Each original edge contributes
at most a prefix and a suffix, or there is just one isolated interior
run. The bound is independent of the fine subdivision. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace Diagram.Split

variable {V E Y : Type*} {H : Diagram V E} (S : H.Split Y)

def LiveBlock (U : Finset S.Gap) (e : E) (a b : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i≤(S.inner e).length), a≤ i → i<b → S.gapAt e i hi∈U

structure LiveRun (U : Finset S.Gap) where
  edge : E
  lo : ℕ
  hi : ℕ
  ordered : lo < hi
  bound : hi ≤ (S.inner edge).length + 1
  live : S.LiveBlock U edge lo hi
  left : ∀ i (hi' : i≤(S.inner edge).length), i+1=lo → S.gapAt edge i hi'∉U
  right : ∀ i (hi' : i≤(S.inner edge).length), i=hi → S.gapAt edge i hi'∉U

namespace LiveRun

variable {S} {U : Finset S.Gap}

@[ext] theorem ext {A B : S.LiveRun U} (he : A.edge=B.edge)
    (hlo : A.lo=B.lo) (hhi : A.hi=B.hi) : A=B := by
  cases A
  cases B
  cases he
  cases hlo
  cases hhi
  rfl

theorem lo_bound (r : S.LiveRun U) : r.lo ≤ (S.inner r.edge).length := by
  have := r.ordered
  have := r.bound
  omega

theorem last_bound (r : S.LiveRun U) : r.hi-1 ≤ (S.inner r.edge).length := by
  have := r.bound
  omega

def firstGap (r : S.LiveRun U) : S.Gap := S.gapAt r.edge r.lo r.lo_bound
def lastGap (r : S.LiveRun U) : S.Gap := S.gapAt r.edge (r.hi-1) r.last_bound

theorem first_mem (r : S.LiveRun U) : r.firstGap∈U :=
  r.live r.lo r.lo_bound le_rfl r.ordered

theorem last_mem (r : S.LiveRun U) : r.lastGap∈U := by
  exact r.live (r.hi-1) r.last_bound (by have := r.ordered;omega) (by have := r.ordered;omega)

theorem same_start_of_overlap {A B : S.LiveRun U} (he : A.edge=B.edge)
    {k : ℕ} (a : A.lo≤k) (a' : k<A.hi) (b : B.lo≤k) (b' : k<B.hi) :
    A.lo=B.lo := by
  have aux {R T : S.LiveRun U} (he' : R.edge=T.edge) (c : R.lo≤k) (c' : k<R.hi)
      (d : T.lo≤k) (lt : R.lo<T.lo) : False := by
    have pb : T.lo-1≤(S.inner T.edge).length := (Nat.sub_le _ _).trans T.lo_bound
    have qb : T.lo-1≤(S.inner R.edge).length := by rwa [he']
    have mem : S.gapAt R.edge (T.lo-1) qb∈U := R.live _ _ (by omega) (by omega)
    have hh : S.gapAt T.edge (T.lo-1) pb∈U := by simpa only [he'] using mem
    exact T.left _ _ (by omega) hh
  rcases lt_trichotomy A.lo B.lo with lt|eq|lt
  · exact (aux he a a' b lt).elim
  · exact eq
  · exact (aux he.symm b b' a lt).elim

theorem same_end_of_overlap {A B : S.LiveRun U} (he : A.edge=B.edge)
    {k : ℕ} (a : A.lo≤k) (a' : k<A.hi) (b : B.lo≤k) (b' : k<B.hi) :
    A.hi=B.hi := by
  have aux {R T : S.LiveRun U} (he' : R.edge=T.edge) (c' : k<R.hi)
      (d : T.lo≤k) (lt : R.hi<T.hi) : False := by
    have tb : R.hi≤(S.inner T.edge).length := by have := T.bound;omega
    have rb : R.hi≤(S.inner R.edge).length := by rwa [he']
    have mem : S.gapAt T.edge R.hi tb∈U := T.live _ _ (by omega) lt
    have hh : S.gapAt R.edge R.hi rb∈U := by simpa only [←he'] using mem
    exact R.right _ _ rfl hh
  rcases lt_trichotomy A.hi B.hi with lt|eq|lt
  · exact (aux he a' b lt).elim
  · exact eq
  · exact (aux he.symm b' a lt).elim

theorem eq_of_overlap {A B : S.LiveRun U} (he : A.edge=B.edge)
    {k : ℕ} (a : A.lo≤k) (a' : k<A.hi) (b : B.lo≤k) (b' : k<B.hi) :
    A=B :=
  LiveRun.ext he (same_start_of_overlap he a a' b b') (same_end_of_overlap he a a' b b')

theorem self_or_ordered {A B : S.LiveRun U} (he : A.edge=B.edge) :
    A=B ∨ A.hi<B.lo ∨ B.hi<A.lo := by
  by_contra! no
  have a : max A.lo B.lo<A.hi := by
    have a1 := A.ordered
    have u : B.lo<A.hi := by
      by_contra! n
      have eq : A.hi=B.lo := le_antisymm n no.2.1
      have hb := B.lo_bound
      have ha : A.hi≤(S.inner A.edge).length := by rwa [he,eq]
      have h : S.gapAt A.edge A.hi ha∈U := by
        simpa only [he,eq,firstGap] using B.first_mem
      exact A.right _ _ rfl h
    omega
  have b : max A.lo B.lo<B.hi := by
    have b1 := B.ordered
    have u : A.lo<B.hi := by
      by_contra! n
      have eq : B.hi=A.lo := le_antisymm n no.2.2
      have ha := A.lo_bound
      have hb : B.hi≤(S.inner B.edge).length := by rwa [←he,eq]
      have h : S.gapAt B.edge B.hi hb∈U := by
        simpa only [←he,eq,firstGap] using A.first_mem
      exact B.right _ _ rfl h
    omega
  exact no.1 (eq_of_overlap he (le_max_left _ _) a (le_max_right _ _) b)

end LiveRun

theorem exists_run {U : Finset S.Gap} (g : S.Gap) (hg : g∈U) :
    ∃ r : S.LiveRun U, r.edge=g.1 ∧ r.lo≤g.2.val ∧ g.2.val<r.hi := by
  rcases g with ⟨e,j⟩
  let k := j.val
  have kb : k≤(S.inner e).length := Nat.le_of_lt_succ j.isLt
  have hK : S.gapAt e k kb∈U := hg
  have start : ∃ a : ℕ, a≤k ∧ S.LiveBlock U e a (k+1) :=
    ⟨k,le_rfl,fun i hi l hi' => by
      have eq : i=k := by omega
      subst i
      exact hK⟩
  let a := Nat.find start
  have ha : a≤k ∧ S.LiveBlock U e a (k+1) := Nat.find_spec start
  let stops := (range ((S.inner e).length+2)).filter (fun b =>
    k<b ∧ S.LiveBlock U e k b)
  have st : k+1∈stops :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,fun i hi h₁ h₂ => ha.2 i hi (ha.1.trans h₁) h₂⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image stops id ⟨_,st⟩
  obtain ⟨bb,kb',block⟩ := mem_filter.mp hb
  have bb' : b ≤ (S.inner e).length+1 := by have := mem_range.mp bb;omega
  refine ⟨⟨e,a,b,by omega,bb',?_,?_,?_⟩,rfl,ha.1,kb'⟩
  · intro i hi h₁ h₂
    by_cases h : i≤k
    · exact ha.2 i hi h₁ (by omega)
    exact block i hi (by omega) h₂
  · intro i hi hEq hUsed
    have h' : i≤k ∧ S.LiveBlock U e i (k+1) := by
      refine ⟨by omega,fun t ht h₁ h₂ => ?_⟩
      rcases eq_or_lt_of_le h₁ with rfl|lt
      · exact hUsed
      exact ha.2 t ht (by omega) h₂
    have hmin : a ≤ i := Nat.find_min' start h'
    omega
  · intro i hi hEq hUsed
    subst i
    have mem : b+1∈stops := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,fun t ht h₁ h₂ => ?_⟩
      by_cases eq : t=b
      · subst t
        exact hUsed
      exact block t ht h₁ (by omega)
    exact (Nat.not_succ_le_self b) (hmax _ mem)

def runOf {U : Finset S.Gap} (g : U) : S.LiveRun U := (S.exists_run g.val g.property).choose

theorem runOf_spec {U : Finset S.Gap} (g : U) :
    (S.runOf g).edge=g.val.1 ∧ (S.runOf g).lo≤g.val.2.val ∧ g.val.2.val<(S.runOf g).hi :=
  (S.exists_run g.val g.property).choose_spec

instance {U : Finset S.Gap} [Fintype E] : Fintype (S.LiveRun U) :=
  Fintype.ofInjective
    (fun r => (⟨r.edge,⟨r.lo,by have := r.lo_bound;omega⟩,⟨r.hi,by have := r.bound;omega⟩⟩ :
      Σ e : E, (Fin ((S.inner e).length+2) × Fin ((S.inner e).length+2))))
    (by intro A B h
        have h₁ := congrArg Sigma.fst h
        have h₂ := congrArg (fun x : Σ e : E, (Fin ((S.inner e).length+2) × Fin ((S.inner e).length+2)) => x.2.1.val) h
        have h₃ := congrArg (fun x : Σ e : E, (Fin ((S.inner e).length+2) × Fin ((S.inner e).length+2)) => x.2.2.val) h
        exact LiveRun.ext h₁ h₂ h₃)

theorem run_reaches_end {U : Finset S.Gap}
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h))
    (base : ∃ (g : S.Gap), g∈U ∧ ∃ u,
      S.diagram.src g=S.vertex u ∨ S.diagram.dst g=S.vertex u)
    (r : S.LiveRun U) : r.lo=0 ∨ r.hi=(S.inner r.edge).length+1 := by
  obtain ⟨g,hg,u,hu⟩ := base
  have A : S.diagram.Linked U (S.vertex u) (S.diagram.src g) := by
    rcases hu with hs|ht
    · simp only [←hs,Linked.refl]
    · rw [←ht];exact (Linked.edge hg).symm
  have hL := A.trans (conn g hg r.firstGap r.first_mem)
  rcases S.prefix_or_suffix_of_vertex r.lo_bound r.first_mem hL with first|last
  · left
    by_contra! no
    exact r.left (r.lo-1) ((Nat.sub_le _ _).trans r.lo_bound) (by omega)
      (first (r.lo-1) (Nat.sub_le _ _))
  · right
    by_contra! no
    have rb := r.bound
    have bb : r.hi≤(S.inner r.edge).length := by omega
    exact r.right _ _ rfl (last _ r.ordered.le bb)

theorem all_runs_eq_of_no_end_gaps {U : Finset S.Gap}
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h))
    (noFirst : ∀ e, S.gapAt e 0 (Nat.zero_le _)∉U)
    (noLast : ∀ e, S.gapAt e (S.inner e).length le_rfl∉U)
    (A B : S.LiveRun U) : A=B := by
  have es : A.edge=B.edge :=
    S.single_old_edge_of_no_end_gaps conn noFirst noLast A.lo_bound A.first_mem _ B.first_mem
  have aux {R T : S.LiveRun U} (es' : R.edge=T.edge) (lt : R.hi<T.lo) : False := by
    have hI : T.lo≤(S.inner R.edge).length := by simpa only [es'] using T.lo_bound
    have hB : S.gapAt R.edge T.lo hI∈U := by simpa only [es',LiveRun.firstGap] using T.first_mem
    have hR : R.hi≤(S.inner R.edge).length := lt.le.trans hI
    exact R.right R.hi hR rfl (S.interior_run_convex conn (noFirst R.edge)
      R.lo_bound hI R.first_mem hB R.ordered.le lt.le)
  rcases LiveRun.self_or_ordered es with eq|lt|lt
  · exact eq
  · exact (aux es lt).elim
  · exact (aux es.symm lt).elim

theorem runs_card_le [Fintype E] {U : Finset S.Gap}
    (conn : ∀ g∈U, ∀ h∈U, S.diagram.Linked U (S.diagram.src g) (S.diagram.src h)) :
    Fintype.card (S.LiveRun U)≤2*Fintype.card E := by
  let key (r : S.LiveRun U) := (r.edge, decide (r.lo=0))
  have hinj : Function.Injective key := by
    intro A B h
    have es : A.edge=B.edge := congrArg Prod.fst h
    have tag : decide (A.lo=0)=decide (B.lo=0) := congrArg Prod.snd h
    by_cases base : ∃ (g : S.Gap), g∈U ∧ ∃ u,
        S.diagram.src g=S.vertex u ∨ S.diagram.dst g=S.vertex u
    · by_cases lo : A.lo=0
      · have bl : B.lo=0 := by
          have ht : decide (B.lo=0)=true := by simpa only [lo,decide_true] using tag.symm
          exact of_decide_eq_true ht
        exact LiveRun.eq_of_overlap es (k:=0) (by omega) (by have := A.ordered;omega)
          (by omega) (by have := B.ordered;omega)
      · have bl : B.lo≠0 := by
          intro h0
          simp [lo,h0] at tag
        have a := (S.run_reaches_end conn base A).resolve_left lo
        have b := (S.run_reaches_end conn base B).resolve_left bl
        have hi : B.hi=A.hi := by rw [b,a,es]
        exact LiveRun.eq_of_overlap es (k:=A.hi-1) (by have := A.ordered;omega) (by have := A.ordered;omega)
          (by have := B.ordered;omega) (by have := A.ordered;omega)
    · apply S.all_runs_eq_of_no_end_gaps conn _ _ A B
      · intro e he
        exact base ⟨_,he,H.src e,.inl (S.path_start_at e)⟩
      · intro e he
        exact base ⟨_,he,H.dst e,.inr (S.path_finish_at e)⟩
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective key hinj

#print axioms exists_run
#print axioms LiveRun.eq_of_overlap
#print axioms runs_card_le

end Diagram.Split
end KiwiLean.R412.Routing

