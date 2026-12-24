import KiwiLean.R418.ContactReservoir
import KiwiLean.R418.PersistentProfile

/-! R418 Lemma 2 from the orbit formulations of BL's singleton cut,
endless-indiscernible triviality, and dp-minimality. No directional-contact
alternative is supplied as a hypothesis. -/
namespace KiwiLean.R418

open Finset
variable {ι κ α : Type*} [LinearOrder ι] [LinearOrder κ] {G : Subgroup (Equiv.Perm α)}

private theorem cut_exterior [NoMinOrder ι] [NoMaxOrder ι] {I : ι → α} (x : α)
    (out : x ∉ PersistentPatch G I) (C : SplitProfile G I x) :
    OrbitIndiscernibleOn G I (C.L ∪ C.R) {x} := by
  classical
  change ¬∀ E : Finset ι, ¬ OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ {x} at out
  push Not at out
  obtain ⟨E,hE⟩ := out
  by_cases left : C.L.Nonempty
  · by_cases right : C.R.Nonempty
    · obtain ⟨l,hl⟩ := left; obtain ⟨r,hr⟩ := right
      apply restore_cut_sequence I x (C.L ∪ C.R) C.L _ _ C.same E (hE.mono (fun _ hw => hw.2))
      · exact (Set.Iio_infinite l).mono (fun a ha => by have H := C.lower (le_of_lt ha) hl; exact ⟨Or.inl H,H⟩)
      · exact (Set.Ioi_infinite r).mono (fun a ha => by
          have H := C.upper (le_of_lt ha) hr; exact ⟨Or.inr H,fun HH => (Set.disjoint_left.mp C.separated) HH H⟩)
    · intro n p q hp hq; apply C.same _ _ _ hp hq
      have H (f : Fin n ↪o ι) (hf : ∀ t, f t ∈ C.L ∪ C.R) : leftCount C.L f = n := by
        have sub (a : ι) (ha : a ∈ indexBlock f) : a ∈ C.L := by
          obtain ⟨j,_,rfl⟩ := mem_map.mp ha; exact (hf j).resolve_right (fun HH => right ⟨_,HH⟩)
        rw [leftCount,filter_true_of_mem sub,indexBlock_card]
      rw [H p hp,H q hq]
  · intro n p q hp hq; apply C.same _ _ _ hp hq
    have H := Set.not_nonempty_iff_eq_empty.mp left; simp [leftCount,H]

private theorem one_exception [NoMinOrder ι] [NoMaxOrder ι] {I : ι → α}
    (cuts : OneCutProfiles G I) {x : α} (out : x ∉ PersistentPatch G I) :
    ∃ e : Option ι, OrbitIndiscernibleOn G I {j | some j ≠ e} {x} := by
  obtain ⟨C,e,he⟩ := cuts x
  exact ⟨e,(cut_exterior x out C).mono (fun j hj => he j hj)⟩

private theorem broken_rows {I : ι → α} (y : α) (C : SplitProfile G I y) (hy : y ∈ PersistentPatch G I)
    {E : Finset ι} (rows : CutRows ι C.L C.R E) {T : Set ℕ} (ht : T.Infinite) :
    ¬OrbitIndiscernibleOn G I (rowDomain rows.pos T) {y} := by
  have sub := rows.inSides T
  have hl := rows.left_infinite ht
  have hr := rows.right_infinite ht C.separated
  obtain ⟨n,r,test⟩ := adjacent_cut_witness I y (C.L ∪ C.R) C.L
    (hl.mono (fun _ hw => ⟨sub hw.1,hw.2⟩)) (hr.mono (fun _ hw => ⟨sub hw.1,hw.2⟩)) C.same (C.sides hy).2.2
  exact cut_break_on_thinning I y (C.L ∪ C.R) C.L (rowDomain rows.pos T) sub hl hr r test

/-- The contact alternative of §5, derived without infinite Ramsey and
with literal persistent patches of the actual singleton sequences. -/
theorem persistent_contact [NoMinOrder ι] [NoMaxOrder ι] [NoMinOrder κ] [NoMaxOrder κ]
    (I : ι ↪ α) (J : κ ↪ α) (cutI : OneCutProfiles G I) (cutJ : OneCutProfiles G J)
    (trivI : EndlessTrivial G I) (trivJ : EndlessTrivial G J) (dp : NoDoubleBreak G I J)
    (meet : (PersistentPatch G I ∩ PersistentPatch G J).Nonempty) :
    (I ⁻¹' PersistentPatch G J).Infinite ∨ (J ⁻¹' PersistentPatch G I).Infinite := by
  classical
  by_cases fI : (I ⁻¹' PersistentPatch G J).Finite
  · by_cases fJ : (J ⁻¹' PersistentPatch G I).Finite
    · exfalso
      obtain ⟨y,hI,hJ⟩ := meet
      obtain ⟨CI,_,_⟩ := cutI y; obtain ⟨CJ,_,_⟩ := cutJ y
      let a := cutRows CI.L CI.R CI.lower CI.upper (CI.sides hI).1 (CI.sides hI).2.1 fI.toFinset
      let b := cutRows CJ.L CJ.R CJ.lower CJ.upper (CJ.sides hJ).1 (CJ.sides hJ).2.1 fJ.toFinset
      have aout (z : ℕ × Fin 2) : I (a.pos z) ∉ PersistentPatch G J :=
        fun H => a.avoid z.1 z.2 (fI.mem_toFinset.mpr H)
      have bout (z : ℕ × Fin 2) : J (b.pos z) ∉ PersistentPatch G I :=
        fun H => b.avoid z.1 z.2 (fJ.mem_toFinset.mpr H)
      choose A hA using fun z => one_exception cutJ (aout z)
      choose B hB using fun z => one_exception cutI (bout z)
      obtain ⟨T,S,hT,hS,_,free⟩ := mutually_exception_free_rows a.pos b.pos A B
      let TI := rowDomain a.pos T
      let SJ := rowDomain b.pos S
      have mutI : IndiscOverSet G I TI (J '' SJ) := by
        intro D hd; apply trivI TI (a.endless hT) D
        intro x hx
        obtain ⟨j,⟨r,hr,c,hc⟩,hj⟩ := hd hx
        subst j; subst x
        apply (hB (r,c)).mono
        rintro _ ⟨i,hi,d,rfl⟩; exact ((free i hi r hr d c).2).symm
      have mutJ : IndiscOverSet G J SJ (I '' TI) := by
        intro D hd; apply trivJ SJ (b.endless hS) D
        intro x hx
        obtain ⟨i,⟨r,hr,c,hc⟩,hi⟩ := hd hx
        subst i; subst x
        apply (hA (r,c)).mono
        rintro _ ⟨j,hj,d,rfl⟩; exact ((free r hr j hj c d).1).symm
      rcases dp TI SJ (a.endless hT) (b.endless hS) mutI mutJ y with fail | fail
      · exact broken_rows y CI hI a hT fail
      · exact broken_rows y CJ hJ b hS fail
    · exact Or.inr fJ
  · exact Or.inl fI

#print axioms persistent_contact
end KiwiLean.R418
