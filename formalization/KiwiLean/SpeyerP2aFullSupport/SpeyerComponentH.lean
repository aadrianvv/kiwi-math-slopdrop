module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponentSplit

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E] {m n k : ℕ}

omit [Finite E] in
theorem comap_disjointSum_chart (M N : Matroid E) (hd : Disjoint M.E N.E)
    (f : Fin (m+2) → E) (g : Fin (n+2) → E)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hF : Set.range f=M.E) (hG : Set.range g=N.E)
    (e : Fin (m+2) ⊕ Fin (n+2) ≃ Fin (k+2)) :
    let j := Sum.elim f g ∘ e.symm
    (M.disjointSum N hd).comap j = ((M.comap f).sum (N.comap g)).mapEquiv e := by
  intro j
  have H (i) : j i∈M.E∪N.E := by
    change Sum.elim f g (e.symm i)∈M.E∪N.E
    cases t : e.symm i with
    | inl a => exact Or.inl (hF ▸ Set.mem_range_self a)
    | inr b => exact Or.inr (hG ▸ Set.mem_range_self b)
  have hj : Function.Injective j := by
    intro x y he
    change Sum.elim f g (e.symm x)=Sum.elim f g (e.symm y) at he
    apply e.symm.injective
    cases hx : e.symm x with
    | inl a =>
      cases hy : e.symm y with
      | inl b => rw [hx,hy] at he; exact congrArg Sum.inl (hf he)
      | inr b =>
        rw [hx,hy] at he
        change f a = g b at he
        exact (Set.disjoint_left.mp hd (hF ▸ Set.mem_range_self a)
          (by rw [he]; exact hG ▸ Set.mem_range_self b)).elim
    | inr a =>
      cases hy : e.symm y with
      | inl b =>
        rw [hx,hy] at he
        change g a = f b at he
        exact (Set.disjoint_left.mp hd (hF ▸ Set.mem_range_self b)
          (by rw [←he]; exact hG ▸ Set.mem_range_self a)).elim
      | inr b => rw [hx,hy] at he; exact congrArg Sum.inr (hg he)
  have hfE (i) : f i∈M.E := hF ▸ Set.mem_range_self i
  have hgE (i) : g i∈N.E := hG ▸ Set.mem_range_self i
  apply Matroid.ext_indep
  · rw [comap_ground_eq,disjointSum_ground_eq,mapEquiv_ground_eq,sum_ground,
      chart_ground M f hF,chart_ground N g hG]
    have U : (Sum.inl '' (univ : Set (Fin (m+2)))) ∪ Sum.inr '' (univ : Set (Fin (n+2))) = univ := by
      ext x
      cases x <;> simp
    rw [U,image_univ,e.range_eq_univ]
    exact eq_univ_of_forall H
  · intro I _
    have EI : j '' I ∩ M.E = f '' (Sum.inl ⁻¹' (e ⁻¹' I)) := by
      ext x
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,hx⟩
        obtain ⟨t,rfl⟩ := e.surjective y
        cases t with
        | inl a => exact ⟨a,hy,by simp [j]⟩
        | inr b =>
          have G : j (e (.inr b)) = g b := by simp [j]
          rw [G] at hx
          exact (Set.disjoint_left.mp hd hx (hgE b)).elim
      · rintro ⟨a,ha,rfl⟩
        exact ⟨⟨e (.inl a),ha,by simp [j]⟩,hfE a⟩
    have EJ : j '' I ∩ N.E = g '' (Sum.inr ⁻¹' (e ⁻¹' I)) := by
      ext x
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,hx⟩
        obtain ⟨t,rfl⟩ := e.surjective y
        cases t with
        | inl a =>
          have G : j (e (.inl a)) = f a := by simp [j]
          rw [G] at hx
          exact (Set.disjoint_left.mp hd (hfE a) hx).elim
        | inr b => exact ⟨b,hy,by simp [j]⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨⟨e (.inr a),ha,by simp [j]⟩,hgE a⟩
    rw [comap_indep_iff,disjointSum_indep_iff,mapEquiv_indep_iff, Equiv.image_symm_eq_preimage,
      sum_indep_iff,comap_indep_iff,comap_indep_iff,EI,EJ]
    simp [hf.injOn,hg.injOn,hj.injOn,show j '' I ⊆ M.E∪N.E by rintro _ ⟨i,_,rfl⟩; exact H i]

#print axioms comap_disjointSum_chart

omit [Finite E] in
theorem cleanChart_factor_data {r : ℕ} (M : Matroid E) (f : Fin (r+2) → E)
    (hf : Function.Injective f) (hF : Set.range f = M.E) (hc : cleanGround M) :
    (M.comap f).E=univ ∧ (∀ i, (M.comap f).IsNonloop i) ∧ (∀ i, ¬(M.comap f).IsColoop i) :=
  ⟨chart_ground M f hF,fun i => (chart_nonloop M f i).mpr (hc (f i) (hF ▸ Set.mem_range_self i)).1,
    fun i => (chart_coloop M f hf hF i).not.mpr (hc (f i) (hF ▸ Set.mem_range_self i)).2⟩

set_option maxHeartbeats 450000 in
theorem actualH_disjointSum (M N : Matroid E) (hd : Disjoint M.E N.E)
    (hM : cleanGround M) (hN : cleanGround N) (hm : M.E.Nonempty) (hn : N.E.Nonempty)
    (hS : cleanGround (M.disjointSum N hd)) :
    actualH (M.disjointSum N hd) = actualH M * actualH N := by
  let m := M.E.ncard-2
  let n := N.E.ncard-2
  have sm : M.E.ncard=m+2 := by have := cleanGround_size_two hM hm; dsimp [m]; omega
  have sn : N.E.ncard=n+2 := by have := cleanGround_size_two hN hn; dsimp [n]; omega
  obtain ⟨f,hf,hF⟩ := ground_chart_exists M m sm
  obtain ⟨g,hg,hG⟩ := ground_chart_exists N n sn
  let k := m+n+2
  let e : Fin (m+2) ⊕ Fin (n+2) ≃ Fin (k+2) :=
    finSumFinEquiv.trans (finCongr (by dsimp [k]; omega))
  let j : Fin (k+2) → E := Sum.elim f g ∘ e.symm
  have hj : Function.Injective j := by
    refine Function.Injective.comp ?_ e.symm.injective
    intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (hf he)
      | inr b =>
        change f a=g b at he
        exact (Set.disjoint_left.mp hd (hF ▸ Set.mem_range_self a)
          (by rw [he]; exact hG ▸ Set.mem_range_self b)).elim
    | inr a =>
      cases y with
      | inl b =>
        change g a=f b at he
        exact (Set.disjoint_left.mp hd (hF ▸ Set.mem_range_self b)
          (by rw [←he]; exact hG ▸ Set.mem_range_self a)).elim
      | inr b => exact congrArg Sum.inr (hg he)
  have hJ : Set.range j = (M.disjointSum N hd).E := by
    unfold j
    rw [e.symm.surjective.range_comp,disjointSum_ground_eq,←hF,←hG]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      cases a with
      | inl i => exact Or.inl ⟨i,rfl⟩
      | inr i => exact Or.inr ⟨i,rfl⟩
    · rintro (⟨a,rfl⟩|⟨b,rfl⟩)
      · exact ⟨.inl a,rfl⟩
      · exact ⟨.inr b,rfl⟩
  let T := standardCharacters (k+2)
  have ht : Function.Injective T := standardCharacters_injective _
  let U (i : Fin (m+2)) := T (e (.inl i))
  let V (i : Fin (n+2)) := T (e (.inr i))
  have hU : Function.Injective U := ht.comp (e.injective.comp Sum.inl_injective)
  have hV : Function.Injective V := ht.comp (e.injective.comp Sum.inr_injective)
  rw [actualH_eq_chart (M.disjointSum N hd) j hj hJ hS T ht,
    actualH_eq_chart M f hf hF hM U hU,actualH_eq_chart N g hg hG hN V hV]
  have F : (M.disjointSum N hd).comap j = ((M.comap f).sum (N.comap g)).mapEquiv e :=
    comap_disjointSum_chart M N hd f g hf hg hF hG e
  have ⟨gM,_,cM⟩ := cleanChart_factor_data M f hf hF hM
  have ⟨gN,_,cN⟩ := cleanChart_factor_data N g hg hG hN
  have ⟨gS,_,cS⟩ := cleanChart_factor_data (M.disjointSum N hd) j hj hJ hS
  rw [F] at gS cS ⊢
  exact classicalHPoly_sum_factor e _ _ gM gN gS cM cN cS T ht

#print axioms actualH_disjointSum
end KiwiLean.Speyer.Structure
