import KiwiLean.P25b.Placement

/-! R408 §5. Uniform placement over all hole colours. A failure on
each side would already occur on the union of two finite tests. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G H : GroupOn α} {S T : Set α} {d : α → α} {L : Finset α}
    {x : α}

/-- Place x either in the moving domain or among the points fixed
by the matching permutation. The choice works on every finite input. -/
theorem placement [Infinite α] [DecidableEq α] (laws : TupleLaws G)
    (o : ∀ n, Finite (TupleOrbits G α n)) (norm : NormalIn H (guard G L))
    (sub : H ≤ guard G L) (ol : Oligo H Set.univ)
    (ls : (L : Set α) ⊆ S) (xs : x ∈ S) (ts : T ⊆ S) (into : d '' S ⊆ T)
    (flow : Flow G (guard H {x}) S d) (lift : Lifts H H S d) (h : Agree H T id d) :
    Agree H (insert x T) id d ∨ Agree (guard H {x}) T id d := by
  classical
  by_contra! no
  obtain ⟨l,r⟩ := no
  unfold Agree at l r
  push Not at l r
  obtain ⟨U,hu,badU⟩ := l
  obtain ⟨V,hv,badV⟩ := r
  let P := U.erase x ∪ V
  have ps : (P : Set α) ⊆ T := by
    intro z hz
    rcases mem_union.mp hz with k|k
    · obtain ⟨ne,mem⟩ := mem_erase.mp k
      exact (hu mem).resolve_left ne
    exact hv k
  have pulse : Pulse G H S L P d :=
    ⟨sub,ls,ps.trans ts,flow.stable,lift,h.mono (Set.union_subset ps into)⟩
  rcases pulse.extend ol laws o norm xs flow with ⟨p,hp,w,b⟩|⟨p,hp,w,b⟩
  · obtain ⟨z,hz,ne⟩ := badU p hp
    by_cases eq : z = x
    · exact ne (eq.symm ▸ b)
    exact ne (w z (mem_union_left _ (mem_erase.mpr ⟨eq,hz⟩)))
  obtain ⟨z,hz,ne⟩ := badV p ⟨hp,fun z hz => (mem_singleton.mp hz).symm ▸ b⟩
  exact ne (w z (mem_union_right _ hz))

abbrev strong (G : GroupOn α) (F : Finset α) := residual (guard G F)

variable {F A B W : Finset α} {e : α → α}

theorem strong_normal (cl : Closed G) :
    NormalIn (strong G F) (guard G F) :=
  NormalIn.residual (fun _ hg _ hh => (guard G F).mul_mem
    ((guard G F).mul_mem hg hh) ((guard G F).inv_mem hg)) (cl.fix _)

theorem strong_oligo [Countable α] (cl : Closed G) (o : Oligo G Set.univ) :
    Oligo (strong G F) Set.univ :=
  (o.guard F (by simp)).residual (cl.fix _) (by simp)

theorem mark_normal [DecidableEq α] (cl : Closed G) :
    NormalIn (guard (strong G F) A) (guard G (F ∪ A)) := by
  intro g hg h hh
  have a (z : α) (hz : z ∈ A) := hg.2 z (mem_union_right _ hz)
  refine ⟨strong_normal cl g ⟨hg.1,fun z hz => hg.2 z (mem_union_left _ hz)⟩ h hh.1,?_⟩
  intro z hz
  change g (h (g.symm z)) = z
  rw [show g.symm z = z from g.symm_apply_eq.mpr (a z hz).symm,hh.2 z hz,a z hz]

/-- A self-context with the identity e² = e on the colours of
tuples of all lengths. The finite set W holds its actual side data. -/
structure Loop (G : GroupOn α) (F W : Finset α) (S : Set α) (e : α → α) : Prop where
  names : (F : Set α) ⊆ S
  side : (W : Set α) ⊆ S
  moves : Agree G S id e
  stable : Set.MapsTo e S S
  lift : Lifts (strong G F) (guard (strong G F) W) S e
  idem : Agree (strong G F) S e (e ∘ e)

/-- The chosen data in A remain in the upper copy, the data in B
are selected from the lower copy. The two copies have e between them. -/
def Placed (G : GroupOn α) (F : Finset α) (S : Set α) (e : α → α) (A B : Finset α) :=
  Agree (guard (strong G F) A) ((B : Set α) ∪ e '' S) id (e ∘ e)

namespace Loop
variable (p : Loop G F W S e)
include p

theorem double : Agree (guard (strong G F) W) S (e ∘ e) ((e ∘ e) ∘ (e ∘ e)) := by
  have low := p.idem.trans (p.idem.input p.stable)
  exact p.lift.map low p.stable (p.stable.comp (p.stable.comp p.stable))

theorem extend [Infinite α] [Countable α] [DecidableEq α] (laws : TupleLaws G)
    (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (aw : A ⊆ W) (bw : B ⊆ W) (xw : x ∈ W) (ok : Placed G F S e A B) :
    Placed G F S e A (insert x B) ∨ Placed G F S e (insert x A) B := by
  let H := guard (strong G F) A
  have sub : H ≤ guard G (F ∪ A) := by
    intro g hg
    have r := residual_le (cl.fix _) hg.1
    exact ⟨r.1,fun z hz => (mem_union.mp hz).elim (r.2 z) (hg.2 z)⟩
  have wk : guard (strong G F) W ≤ H :=
    fun _ hg => ⟨hg.1,fun z hz => hg.2 z (aw hz)⟩
  have flow : Flow G (guard H {x}) S (e ∘ e) :=
    ⟨p.moves.trans (p.moves.input p.stable),p.stable.comp p.stable,
      p.double.weaken (fun _ h => ⟨wk h,fun z hz => (mem_singleton.mp hz).symm ▸ h.2 x xw⟩)⟩
  have lift : Lifts H H S (e ∘ e) := by
    have step : Lifts H H S e := by
      intro V hv g hg u
      obtain ⟨f,hf,w⟩ := p.lift V hv g hg.1 u
      exact ⟨f,wk hf,w⟩
    exact step.comp step p.stable
  have ol : Oligo H Set.univ := (strong_oligo cl (oligo_univ o)).guard A (by simp)
  have ls : (↑(F ∪ A) : Set α) ⊆ S := by
    rw [coe_union]
    exact Set.union_subset p.names (fun _ h => p.side (aw h))
  have ts : ((B : Set α) ∪ e '' S) ⊆ S :=
    Set.union_subset (fun _ h => p.side (bw h)) p.stable.image_subset
  have into : (e ∘ e) '' S ⊆ (B : Set α) ∪ e '' S := by
    rintro z ⟨y,hy,rfl⟩
    exact .inr ⟨e y,p.stable hy,rfl⟩
  rcases placement laws o (mark_normal cl) sub ol ls (p.side xw) ts into flow lift ok with h|h
  · left
    unfold Placed
    rwa [coe_insert,Set.insert_union]
  right
  apply h.weaken
  intro g hg
  refine ⟨hg.1.1,?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|u
  · exact hg.2 _ (mem_singleton_self _)
  exact hg.1.2 z u

end Loop
#print axioms Loop.extend
end KiwiLean.P25b
