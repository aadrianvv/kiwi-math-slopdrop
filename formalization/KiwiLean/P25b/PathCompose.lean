import KiwiLean.P25b.PathRecord

/-! R408 §3. Extend the omission record down an arbitrary raw edge.
At a fresh exterior edge, absorb all older cells inside the new one.
The new cell itself is dispensable if it misses the top names. -/

namespace KiwiLean.P25b
open Finset KiwiLean.R418 KiwiLean.P25a
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {S T X : Set α} {O : Finset (Set α)}
    {F E D : Finset α} {e d : α → α} {p : Equiv.Perm α}

structure Transit (G : GroupOn α) (F E : Finset α) (S : Set α) (d : α → α) : Prop where
  stable : Stable (strong G E) S
  lift : Lifts (strong G E) (strong G F) S d
  record : ∃ p O, Record G F E S d p O

theorem Transit.refl (stable : Stable (strong G F) S) : Transit G F F S id :=
  ⟨stable,fun _ _ g hg _ => ⟨g,hg,fun _ _ => rfl⟩,1,∅,G.one_mem,Pack.empty G,
    by simp [ClearOf],by simp,Agree.refl _ _ id⟩

namespace Transit
variable (t : Transit G F E S d)
include t

private theorem paste (r : Record G F E S d p O)
    (into : Set.MapsTo e T S) {Z : Set α} (small : Z ⊆ T ∩ ClearOf O)
    (acts : Agree (strong G E) Z id e) : Agree (strong G F) Z p (d ∘ e) := by
  have src : Set.MapsTo id Z S := by
    intro z hz
    obtain ⟨g,hg,w⟩ := acts {z} (by simpa using hz)
    exact (t.stable.iff hg (id z)).mp ((w z (mem_singleton_self _)).symm ▸ into (small hz).1)
  exact (r.agree.mono (fun _ hz => ⟨src hz,(small hz).2⟩)).trans
    (t.lift.map acts src (fun _ hz => into (small hz).1))

theorem append [Countable α] [DecidableEq α] (laws : RowLaws G)
    (cl : Closed G) (o : Oligo G Set.univ) (st : Stable (strong G D) T)
    (into : Set.MapsTo e T S) (lift : Lifts (strong G D) (strong G E) T e)
    (raw : Raw G E D e) : Transit G F D T (d ∘ e) := by
  classical
  have go := lift.comp t.lift into
  refine ⟨st,go,?_⟩
  obtain ⟨p,O,r⟩ := t.record
  rcases raw with rfl|⟨X,A,B,cell,sup,out,_,_,acts⟩
  · obtain ⟨q,P,m,names⟩ := r.prepare laws cl o t.stable t.lift D
    exact ⟨q,P,m.mem,m.pack,names,m.meet,t.paste m into (Set.Subset.rfl)
      (Agree.refl _ _ id)⟩
  obtain ⟨K,a,row,ha,eq,aa,size,sub,_⟩ := cell
  have hole : Hole G X := ⟨K,a,row,ha,eq⟩
  have sx : Stable (guard G A) X := by
    rw [eq,aa]
    exact laws.named row ha size sub
  obtain ⟨q,P,m,names⟩ := r.prepare laws cl o t.stable t.lift (D ∪ A)
  have noD : (D : Set α) ⊆ ClearOf P := fun _ h => names (mem_union_left _ h)
  have noA : (A : Set α) ⊆ ClearOf P := fun _ h => names (mem_union_right _ h)
  let R := P.filter (fun Y => Y ⊆ Xᶜ)
  have rp : R ⊆ P := filter_subset ..
  have sep (Y) (h : Y ∈ R) : Y ⊆ Xᶜ := (mem_filter.mp h).2
  have named : (A : Set α) ⊆ ClearOf R := fun _ h Y hy => noA h Y (rp hy)
  have added : Pack G (insert X R) := (m.pack.mono rp).add laws hole sx named sep
  have clear : (D : Set α) ⊆ ClearOf R := fun _ h Y hy => noD h Y (rp hy)
  have meet (Y) (h : Y ∈ R) := m.meet Y (rp h)
  have prior : ClearOf (insert X R) ⊆ ClearOf P := by
    intro z hz Y hy
    have away : (A : Set α) ⊆ Yᶜ := fun _ h => noA h _ hy
    rcases (m.pack.holes Y hy).side laws cl o away sx sup with l|u
    · exact fun k => hz X (mem_insert_self ..) (l k)
    exact hz Y (mem_insert_of_mem (mem_filter.mpr ⟨hy,u⟩))
  have ok : Agree (strong G F) (T ∩ ClearOf (insert X R)) q (d ∘ e) :=
    t.paste m into (fun _ hz => ⟨hz.1,prior hz.2⟩)
      (acts.mono (fun _ hz => hz.2 X (mem_insert_self ..)))
  by_cases hit : ∃ z ∈ X, q z ∈ F
  · refine ⟨q,insert X R,m.mem,added,?_,?_,ok⟩
    · intro z hz Y hy
      rcases mem_insert.mp hy with rfl|u
      · exact out hz
      exact clear hz Y u
    intro Y hy
    rcases mem_insert.mp hy with rfl|u
    · exact hit
    exact meet Y u
  push Not at hit
  have new : X ∉ R := by
    intro h
    obtain ⟨z,hz,hf⟩ := meet X h
    exact hit z hz hf
  exact ⟨q,R,m.mem,m.pack.mono rp,clear,meet,discard laws cl o new added out m.mem hit st go ok⟩

end Transit
#print axioms Transit.append
end KiwiLean.P25b
