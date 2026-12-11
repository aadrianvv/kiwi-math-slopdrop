import KiwiLean.WordTrees.Wave53_1Transport

namespace KiwiLean.Wave53_1
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

omit [DecidableEq X] in
theorem cycle_eq_cycleVertices {F : X → X} {C : Finset X} (h : IsOrbitCycle F C)
    {x : X} (hx : x∈C) : cycleVertices F x=C := by
  refine cycle_eq_of_overlap (periodic_cycleVertices (cycle_points_periodic h hx)) h ?_ hx
  exact mem_cycleVertices.mpr ⟨0,rfl⟩

omit [DecidableEq X] in
theorem fixed_cycleVertices {F : X → X} {x : X} (h : F x=x) : cycleVertices F x={x} := by
  classical
  ext y
  rw [mem_cycleVertices,Finset.mem_singleton]
  constructor
  · rintro ⟨n,rfl⟩
    exact IsFixedPt.iterate h n
  · rintro rfl
    exact ⟨0,rfl⟩

theorem support_cycleVertices (σ : Equiv.Perm X) {x : X} (hx : σ x≠x) :
    cycleVertices σ x=(σ.cycleOf x).support := by
  ext y
  rw [mem_cycleVertices,Equiv.Perm.mem_support_cycleOf_iff' hx]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨(n : ℤ),?_⟩
    rwa [zpow_natCast,Equiv.Perm.coe_pow]
  · intro h
    obtain ⟨n,_,_,hn⟩ := h.exists_pow_eq σ
    exact ⟨n,by simpa only [Equiv.Perm.coe_pow] using hn⟩

theorem supports_injective_on (σ : Equiv.Perm X) :
    Set.InjOn Equiv.Perm.support (σ.cycleFactorsFinset : Set (Equiv.Perm X)) := by
  intro U hu V hv h
  have hu' : U∈σ.cycleFactorsFinset := hu
  have hv' : V∈σ.cycleFactorsFinset := hv
  have hcy := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hu').1
  obtain ⟨x,hx⟩ := hcy.nonempty_support
  exact (Equiv.Perm.cycle_is_cycleOf hx hu').trans
    (Equiv.Perm.cycle_is_cycleOf (h ▸ hx) hv').symm

theorem cycles_perm_union (σ : Equiv.Perm X) :
    cycles σ =
      (σ.cycleFactorsFinset.image Equiv.Perm.support) ∪
        ((Finset.univ \ σ.support).image fun x => ({x} : Finset X)) := by
  ext C
  constructor
  · intro hC
    obtain ⟨x,hx⟩ := (mem_cycles.mp hC).1
    have hshape := cycle_eq_cycleVertices (mem_cycles.mp hC) hx
    by_cases hfix : σ x=x
    · have hc : C={x} := hshape.symm.trans (fixed_cycleVertices hfix)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,by simp [hfix],hc.symm⟩)
    · have hx' : x∈σ.support := Equiv.Perm.mem_support.mpr hfix
      have hc := support_cycleVertices σ hfix
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨σ.cycleOf x,σ.cycleOf_mem_cycleFactorsFinset_iff.mpr hx',hc.symm.trans hshape⟩)
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp h
      have hcy := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hU).1
      obtain ⟨x,hx⟩ := hcy.nonempty_support
      have eq := Equiv.Perm.cycle_is_cycleOf hx hU
      have hx' : σ x≠x := by
        have hf : x∈(σ.cycleOf x).support := eq ▸ hx
        exact Equiv.Perm.mem_support.mp (σ.support_cycleOf_le x hf)
      rw [eq,←support_cycleVertices σ hx']
      exact mem_cycles.mpr (periodic_cycleVertices (σ.injective.mem_periodicPts x))
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      have hfix : σ x=x := Equiv.Perm.notMem_support.mp (Finset.mem_sdiff.mp hx).2
      rw [←fixed_cycleVertices hfix]
      exact mem_cycles.mpr (periodic_cycleVertices (σ.injective.mem_periodicPts x))


noncomputable def cycleSizes (F : X → X) : Multiset ℕ := (cycles F).val.map Finset.card

theorem cycleSizes_perm (σ : Equiv.Perm X) :
    cycleSizes σ=σ.partition.parts := by
  let P := σ.cycleFactorsFinset.image Equiv.Perm.support
  let Q := (Finset.univ \ σ.support).image fun x => ({x} : Finset X)
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    obtain ⟨C,hC,hct⟩ := Finset.mem_image.mp hT
    obtain ⟨y,_,hyt⟩ := Finset.mem_image.mp hT'
    have hc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hC).1.two_le_card_support
    rw [hct,←hyt,Finset.card_singleton] at hc
    omega
  have es : (cycles σ).val=P.val+Q.val := by
    rw [cycles_perm_union σ]
    change (P∪Q).val=P.val+Q.val
    rw [←Finset.disjUnion_eq_union P Q hd]
    rfl
  have hp : P.val.map Finset.card=σ.cycleType := by
    change (σ.cycleFactorsFinset.image Equiv.Perm.support).val.map Finset.card=_
    rw [Finset.image_val_of_injOn (supports_injective_on σ),Multiset.map_map,Equiv.Perm.cycleType_def]
  have hInj : Set.InjOn (fun x : X => ({x} : Finset X)) (↑(Finset.univ \ σ.support) : Set X) :=
    fun _ _ _ _ h => Finset.singleton_injective h
  have hq : Q.val.map Finset.card=Multiset.replicate (Fintype.card X-σ.support.card) 1 := by
    change ((Finset.univ \ σ.support).image (fun x : X => ({x} : Finset X))).val.map Finset.card=_
    rw [Finset.image_val_of_injOn hInj,Multiset.map_map]
    simp
  rw [cycleSizes,es,Multiset.map_add,hp,hq,Equiv.Perm.parts_partition]

#print axioms cycleSizes_perm
end KiwiLean.Wave53_1
