import KiwiLean.P25a.RowExchange

/-! R407. Two unrelated failed exchanges would break two mutually
indiscernible sequences over the same singleton. Thus all failed
exchanges meet, and a fresh third point rules out the triangle. -/

namespace KiwiLean.P25a.TupleLaws
open Finset KiwiLean.R418 KiwiLean.R418.CanonicalLayers KiwiLean.R418.StronglyMinimalAction
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A B C : Set α} {D P Q : Finset α}
    {a b c d y : α}

private theorem from_set (e : ℚ ≃ B) (i : SetIndiscernible G B D) :
    TI G (single (Subtype.val ∘ e)) D := by
  apply single_iff.mpr
  intro n p q _ _
  exact i n (p.toEmbedding.trans e.toEmbedding) (q.toEmbedding.trans e.toEmbedding)

private theorem from_outside (r : Row G A) (e : ℚ ≃ B) (sub : B ⊆ A)
    (hy : y ∈ A) (out : y ∉ B) : TI G (single (Subtype.val ∘ e)) {y} := by
  apply from_set
  have i := (r.self hy).2.2
  exact i.weaken (fun z hz => ⟨sub hz,fun eq => out ((show z = y from eq) ▸ hz)⟩)

variable (h : TupleLaws G)
include h

private theorem broken (r : Row G A) (e : ℚ ≃ B) (sub : B ⊆ A)
    (fail : FailedMove G A D a b P) (ha : a ∈ B) (hb : b ∈ B)
    (off : ∀ z ∈ P, z ∉ B) :
    ¬ TI G (single (Subtype.val ∘ e)) D := by
  classical
  intro good
  let I := single (Subtype.val ∘ e)
  have both : TI G I (D ∪ P) := by
    apply h.trivial (from_set e (r.ind.weaken sub))
    intro z hz
    rcases mem_union.mp hz with hd|hp
    · intro n p q
      obtain ⟨g,fg,m⟩ := good n p q
      exact ⟨g,fun _ hw => fg _ ((mem_singleton.mp hw).symm ▸ hd),m⟩
    exact from_outside r e sub (fail.inside z hp) (off z hp)
  let pt (z : B) : Fin 1 ↪o ℚ := .ofStrictMono (fun _ => e.symm z)
    (fun _ _ lt => (lt.ne (Subsingleton.elim _ _)).elim)
  obtain ⟨g,fg,m⟩ := both 1 (pt ⟨a,ha⟩) (pt ⟨b,hb⟩)
  apply fail.fail g (fun z hz => fg z (mem_union_left _ hz))
    (fun z hz => fg z (mem_union_right _ hz))
  have move := m 0 0
  change g.val (e (e.symm ⟨a,ha⟩)).val = (e (e.symm ⟨b,hb⟩)).val at move
  simpa only [e.apply_symm_apply] using move

variable [Countable α]

theorem joint (r : Row G A) (all : ∀ z ∈ D, SetIndiscernible G A {z}) :
    SetIndiscernible G A D := by
  by_contra no
  obtain ⟨x,z,P,fail⟩ := failed_move r.large no
  let B := A \ (P : Set α)
  let _ : Infinite B := (r.large.sdiff P.finite_toSet).to_subtype
  let e := (nonempty_equiv_of_countable.some : ℚ ≃ B)
  apply h.broken r e Set.sdiff_subset fail ⟨fail.left,fail.off_left⟩
    ⟨fail.right,fail.off_right⟩ (fun _ hp hz => hz.2 hp)
  exact h.trivial (from_set e (r.ind.weaken Set.sdiff_subset)) D
    (fun z hz => from_set e ((all z hz).weaken Set.sdiff_subset))

private theorem meet (r : Row G A) (ab : FailedMove G A {y} a b P)
    (cd : FailedMove G A {y} c d Q) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    False := by
  classical
  let E := P ∪ Q ∪ {a,b,c,d}
  let T := A \ (E : Set α)
  let _ : Infinite T := (r.large.sdiff E.finite_toSet).to_subtype
  let f := (nonempty_equiv_of_countable.some : (ℕ ⊕ ℕ) ≃ T)
  let u := Subtype.val ∘ f
  have inj : Function.Injective u := Subtype.val_injective.comp f.injective
  let L : Set α := {a,b} ∪ Set.range (u ∘ Sum.inl)
  let R : Set α := {c,d} ∪ Set.range (u ∘ Sum.inr)
  have _ : Infinite L := ((Set.infinite_range_of_injective
    (inj.comp (Sum.inl_injective (β := ℕ) : Function.Injective (@Sum.inl ℕ ℕ)))).mono
    (Set.subset_union_right (s := ({a,b} : Set α)))).to_subtype
  have _ : Infinite R := ((Set.infinite_range_of_injective
    (inj.comp (Sum.inr_injective (α := ℕ) : Function.Injective (@Sum.inr ℕ ℕ)))).mono
    (Set.subset_union_right (s := ({c,d} : Set α)))).to_subtype
  have la : L ⊆ A := by
    rintro z ((rfl|rfl)|⟨i,rfl⟩)
    · exact ab.left
    · exact ab.right
    · exact (f (.inl i)).property.1
  have ra : R ⊆ A := by
    rintro z ((rfl|rfl)|⟨i,rfl⟩)
    · exact cd.left
    · exact cd.right
    · exact (f (.inr i)).property.1
  have avoid (i) : u i ∉ E := (f i).property.2
  have dis : Disjoint L R := by
    apply Set.disjoint_left.mpr
    rintro z (e|⟨i,rfl⟩) (e'|⟨j,hj⟩)
    · rcases e with rfl|rfl
      · exact e'.elim ac ad
      · exact e'.elim bc bd
    · exact avoid (.inr j) (by change u (.inr j) = z at hj; rw [hj]; rcases e with rfl|rfl <;> simp [E])
    · exact avoid (.inl i) (by change u (.inl i) ∈ ({c,d} : Set α) at e'; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e'; rcases e' with eq|eq <;> simp [eq,E])
    · cases inj hj
  let l := (nonempty_equiv_of_countable.some : ℚ ≃ L)
  let k := (nonempty_equiv_of_countable.some : ℚ ≃ R)
  have lf : ∀ z ∈ P, z ∉ L := by
    rintro z hz ((rfl|rfl)|⟨i,rfl⟩)
    · exact ab.off_left hz
    · exact ab.off_right hz
    · exact avoid (.inl i) (mem_union_left _ (mem_union_left _ hz))
  have rf : ∀ z ∈ Q, z ∉ R := by
    rintro z hz ((rfl|rfl)|⟨i,rfl⟩)
    · exact cd.off_left hz
    · exact cd.off_right hz
    · exact avoid (.inr i) (mem_union_left _ (mem_union_right _ hz))
  have left := h.broken r l la ab (.inl (.inl rfl)) (.inl (.inr rfl)) lf
  have right := h.broken r k ra cd (.inl (.inl rfl)) (.inl (.inr rfl)) rf
  exact (h.exclusion (from_set l (r.ind.weaken la)) (from_set k (r.ind.weaken ra))
    (fun i _ => from_outside r l la (ra (k i).property)
      (fun z => Set.disjoint_left.mp dis z (k i).property))
    (fun i _ => from_outside r k ra (la (l i).property)
      (Set.disjoint_left.mp dis (l i).property)) y).elim left right


theorem repair (r : Row G A) (bad : ¬SetIndiscernible G A {y}) :
    ∃ a, y ∈ fibre G A a := by
  classical
  by_contra! no
  obtain ⟨a,b,P,ab⟩ := failed_move r.large bad
  have another (z : α) (hz : z ∈ A) :
      ∃ c d Q, FailedMove G A {y} c d Q ∧ z ≠ c ∧ z ≠ d := by
    have nd : ¬SetIndiscernible G (A \ {z}) {y} := fun ok => no z ⟨hz,bad,ok⟩
    obtain ⟨c,d,Q,m⟩ := failed_move (r.large.sdiff (Set.finite_singleton z)) nd
    exact ⟨c,d,Q,⟨m.left.1,m.right.1,fun t ht => (m.inside t ht).1,
      m.off_left,m.off_right,m.fail⟩,Ne.symm m.left.2,Ne.symm m.right.2⟩
  obtain ⟨c,d,Q,cd,ac,ad⟩ := another a ab.left
  obtain ⟨e,f,U,ef,be,bf⟩ := another b ab.right
  obtain ⟨z,hz,off⟩ := r.large.exists_notMem_finset (P ∪ {c,d,e,f})
  simp only [mem_union,mem_insert,mem_singleton,not_or] at off
  have ok {u v w : α} {V : Finset α} (hu : u ∈ A) (nu : u ∉ P)
      (m : FailedMove G A {y} v w V) (uv : u ≠ v) (uw : u ≠ w)
      (zv : z ≠ v) (zw : z ≠ w) : ∃ g : G, Fixes G {y} g ∧ Fixes G P g ∧ g.val u = z := by
    by_contra! fail
    exact h.meet r ⟨hu,hz,ab.inside,nu,off.1,fail⟩ m uv uw zv zw
  obtain ⟨g,gy,gp,ga⟩ := ok ab.left ab.off_left cd ac ad off.2.1 off.2.2.1
  obtain ⟨k,ky,kp,kb⟩ := ok ab.right ab.off_right ef be bf off.2.2.2.1 off.2.2.2.2
  exact ab.fail (k⁻¹*g) (fixes_mul G (fixes_inv G ky) gy)
    (fixes_mul G (fixes_inv G kp) gp) (k.val.symm_apply_eq.mpr (ga.trans kb.symm))

theorem rows : RowLaws G := ⟨fun r b => h.repair r b,fun r j => h.joint r j⟩

end KiwiLean.P25a.TupleLaws

namespace KiwiLean.P25a
open KiwiLean.R418
set_option autoImplicit false

theorem growth_of_tuple_laws {α : Type*} [Infinite α] [Countable α] [DecidableEq α]
    {G : GroupOn α} (cl : Closed G) (o : ∀ n, Finite (TupleOrbits G α n))
    (h : TupleLaws G) : AtMostExponential G :=
  growth_of_sequence_laws cl o h.rows h.sequences h

#print axioms TupleLaws.rows
#print axioms growth_of_tuple_laws
end KiwiLean.P25a
