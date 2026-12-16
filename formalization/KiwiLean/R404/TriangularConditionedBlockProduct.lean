import KiwiLean.R404.TriangularCylinderHarris

/-! R404: condition on arbitrary disjoint local site-color events,
and reconstruct an actual full-plane product configuration from
one exterior and the independently conditioned local blocks.
The same reconstruction assembles local couplings with a shared
global exterior. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem cond_finitePi_box {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (E : ∀ i, Set (X i)) (hE : ∀ i, MeasurableSet (E i)) :
    ((Measure.pi μ)[|Set.pi univ E]) = Measure.pi (fun i => (μ i)[|E i]) := by
  symm
  apply Measure.pi_eq
  intro F hF
  have he : Set.pi univ E ∩ Set.pi univ F = Set.pi univ (fun i => E i ∩ F i) := by
    ext x
    simp [forall_and]
  rw [cond_apply (MeasurableSet.univ_pi hE),he,Measure.pi_pi,Measure.pi_pi]
  rw [ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top (μ j) (E j))),← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (cond_apply (hE i) (μ i) (F i)).symm

theorem cond_prod_inner {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν] (E : Set Y) :
    (μ.prod ν)[|univ ×ˢ E] = μ.prod (ν[|E]) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod,measure_univ,one_mul,← Measure.prod_restrict,
    Measure.restrict_univ,Measure.prod_smul_right]

abbrev ColorBlockParts {ι : Type*} (D : ι → Set Site) :=
  (maskBlock D none → Bool) × ((i : ι) → D i → Bool)

def joinColorBlocks {ι : Type*} (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (p : ColorBlockParts D) : Config :=
  fun x =>
    match (maskEquiv D hD).symm x with
    | ⟨none,z⟩ => p.1 z
    | ⟨some i,z⟩ => p.2 i z

theorem measurable_joinColorBlocks {ι : Type*} (D : ι → Set Site) (hD : Pairwise (Disjoint on D)) :
    Measurable (joinColorBlocks D hD) := by
  apply Measurable.of_eval
  intro x
  unfold joinColorBlocks
  rcases (maskEquiv D hD).symm x with ⟨i,z⟩
  cases i with
  | none => exact (measurable_pi_apply z).comp measurable_fst
  | some i => exact (measurable_pi_apply z).comp ((measurable_pi_apply i).comp measurable_snd)

theorem readColors_joinColorBlocks {ι : Type*} (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (p : ColorBlockParts D) (i : ι) :
    readColors (D i) (joinColorBlocks D hD p) = p.2 i := by
  funext z
  change joinColorBlocks D hD p ((maskEquiv D hD) ⟨some i,z⟩) = p.2 i z
  unfold joinColorBlocks
  rw [Equiv.symm_apply_apply]

theorem readExterior_joinColorBlocks {ι : Type*} (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (p : ColorBlockParts D) :
    readColors (maskBlock D none) (joinColorBlocks D hD p) = p.1 := by
  funext z
  change joinColorBlocks D hD p ((maskEquiv D hD) ⟨none,z⟩) = p.1 z
  unfold joinColorBlocks
  rw [Equiv.symm_apply_apply]

private theorem joinColorBlocks_dissection {ι : Type*} (D : ι → Set Site) (hD : Pairwise (Disjoint on D)) :
    joinColorBlocks D hD ∘ infiniteSiteDissection (A := Bool) (maskEquiv D hD) = id := by
  funext ω x
  let e := maskEquiv D hD
  have h (z : Σ i : Option ι, maskBlock D i) :
      joinColorBlocks D hD (infiniteSiteDissection (A := Bool) e ω) (e z) = ω (e z) := by
    unfold joinColorBlocks
    rw [show (maskEquiv D hD).symm (e z) = z from e.symm_apply_apply z]
    obtain ⟨i,a⟩ := z
    cases i <;> rfl
  change joinColorBlocks D hD (infiniteSiteDissection (A := Bool) e ω) x = ω x
  simpa only [e.apply_symm_apply] using h (e.symm x)

theorem measurePreserving_joinColorBlocks_conditioned {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (E : ∀ i, Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i)) :
    MeasurePreserving (joinColorBlocks D hD)
      ((colorsOnLaw (maskBlock D none) p).prod (Measure.pi fun i => (colorsOnLaw (D i) p)[|E i]))
      ((siteLaw p)[|⋂ i, readColors (D i) ⁻¹' E i]) := by
  let Φ : Config → ColorBlockParts D := infiniteSiteDissection (A := Bool) (maskEquiv D hD)
  let μ := siteLaw p
  let ν := colorsOnLaw (maskBlock D none) p
  let νi := fun i : ι => colorsOnLaw (D i) p
  let _ (i : ι) : IsProbabilityMeasure (νi i) := by dsimp [νi]; infer_instance
  let _ (i : ι) : IsFiniteMeasure (νi i) := by dsimp [νi]; infer_instance
  let _ : IsFiniteMeasure (Measure.pi νi) := by
    constructor
    rw [Measure.pi_univ]
    exact ENNReal.prod_lt_top (fun i _ => measure_lt_top (νi i) _)
  have hΦ : MeasurePreserving Φ μ (ν.prod (Measure.pi νi)) :=
    measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p) (maskEquiv D hD)
  have he : (⋂ i, readColors (D i) ⁻¹' E i) = Φ ⁻¹' (univ ×ˢ Set.pi univ E) := by
    ext ω
    rw [Set.mem_iInter]
    change (∀ i, readColors (D i) ω ∈ E i) ↔
      ((Φ ω).1 ∈ (univ : Set (maskBlock D none → Bool)) ∧ ∀ i ∈ (univ : Set ι), (Φ ω).2 i ∈ E i)
    exact ⟨fun h => ⟨mem_univ _,fun i _ => h i⟩,fun h i => h.2 i (mem_univ _)⟩
  have hP := measurePreserving_cond_preimage hΦ (MeasurableSet.univ.prod (MeasurableSet.univ_pi hE))
  change MeasurePreserving Φ (μ[|Φ ⁻¹' (univ ×ˢ Set.pi univ E)])
    ((ν.prod (Measure.pi νi))[|univ ×ˢ Set.pi univ E]) at hP
  rw [cond_prod_inner ν (Measure.pi νi) (Set.pi univ E),cond_finitePi_box νi E hE] at hP
  refine ⟨measurable_joinColorBlocks D hD,?_⟩
  rw [he,← hP.map_eq,Measure.map_map (measurable_joinColorBlocks D hD) hP.measurable]
  change Measure.map (joinColorBlocks D hD ∘ infiniteSiteDissection (maskEquiv D hD)) _ = _
  rw [joinColorBlocks_dissection,Measure.map_id]

private theorem measurableSet_eqOutsideBlocks {ι : Type*} (D : ι → Set Site) :
    MeasurableSet {q : Config × Config | Set.EqOn q.1 q.2 (maskBlock D none)} := by
  have he : {q : Config × Config | Set.EqOn q.1 q.2 (maskBlock D none)} =
      ⋂ z : maskBlock D none, {q | q.1 z.val = q.2 z.val} := by
    ext q
    simp [Set.EqOn]
  rw [he]
  exact MeasurableSet.iInter fun z => measurableSet_eq_fun
    ((measurable_pi_apply z.val).comp measurable_fst) ((measurable_pi_apply z.val).comp measurable_snd)

/-- Assemble all local couplings independently and sample the shared
exterior once. The reconstructed global laws really are the
simultaneously conditioned site laws, every local projection retains
its supplied coupling, and the colors agree off all the local blocks. -/
theorem exists_conditioned_block_coupling {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) (D : ι → Set Site) (hD : Pairwise (Disjoint on D))
    (E G : ∀ i, Set (D i → Bool)) (hE : ∀ i, MeasurableSet (E i)) (hG : ∀ i, MeasurableSet (G i))
    (γ : ∀ i, Measure ((D i → Bool) × (D i → Bool))) [∀ i, IsProbabilityMeasure (γ i)]
    (h₁ : ∀ i, MeasurePreserving Prod.fst (γ i) ((colorsOnLaw (D i) p)[|E i]))
    (h₂ : ∀ i, MeasurePreserving Prod.snd (γ i) ((colorsOnLaw (D i) p)[|G i])) :
    ∃ Γ : Measure (Config × Config), IsProbabilityMeasure Γ ∧
      MeasurePreserving Prod.fst Γ ((siteLaw p)[|⋂ i, readColors (D i) ⁻¹' E i]) ∧
      MeasurePreserving Prod.snd Γ ((siteLaw p)[|⋂ i, readColors (D i) ⁻¹' G i]) ∧
      (∀ i, MeasurePreserving (fun q : Config × Config => (readColors (D i) q.1,readColors (D i) q.2)) Γ (γ i)) ∧
      ∀ᵐ q ∂Γ, Set.EqOn q.1 q.2 (maskBlock D none) := by
  let Z := (maskBlock D none → Bool) × ((i : ι) → (D i → Bool) × (D i → Bool))
  let ν := colorsOnLaw (maskBlock D none) p
  let M := ν.prod (Measure.pi γ)
  let f₁ (x : Z) : ColorBlockParts D := (x.1,fun i => (x.2 i).1)
  let f₂ (x : Z) : ColorBlockParts D := (x.1,fun i => (x.2 i).2)
  let F (x : Z) : Config × Config := (joinColorBlocks D hD (f₁ x),joinColorBlocks D hD (f₂ x))
  let sf₁ (i : ι) : SigmaFinite ((γ i).map Prod.fst) := by
    let _ : IsProbabilityMeasure ((γ i).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    infer_instance
  let sf₂ (i : ι) : SigmaFinite ((γ i).map Prod.snd) := by
    let _ : IsProbabilityMeasure ((γ i).map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    infer_instance
  have hm₁ : MeasurePreserving f₁ M
      (ν.prod (Measure.pi fun i => (colorsOnLaw (D i) p)[|E i])) := by
    refine (MeasurePreserving.id ν).prod ⟨Measurable.of_eval
      (fun i => measurable_fst.comp (measurable_pi_apply i)),?_⟩
    change Measure.map (fun x : (i : ι) → (D i → Bool) × (D i → Bool) => fun i => (x i).1) (Measure.pi γ) = _
    rw [Measure.pi_map_pi (hμ := sf₁) (fun _ => measurable_fst.aemeasurable)]
    congr
    funext i
    exact (h₁ i).map_eq
  have hm₂ : MeasurePreserving f₂ M
      (ν.prod (Measure.pi fun i => (colorsOnLaw (D i) p)[|G i])) := by
    refine (MeasurePreserving.id ν).prod ⟨Measurable.of_eval
      (fun i => measurable_snd.comp (measurable_pi_apply i)),?_⟩
    change Measure.map (fun x : (i : ι) → (D i → Bool) × (D i → Bool) => fun i => (x i).2) (Measure.pi γ) = _
    rw [Measure.pi_map_pi (hμ := sf₂) (fun _ => measurable_snd.aemeasurable)]
    congr
    funext i
    exact (h₂ i).map_eq
  have hmJoin := measurable_joinColorBlocks D hD
  have hmF : Measurable F := (hmJoin.comp hm₁.measurable).prodMk (hmJoin.comp hm₂.measurable)
  let Γ := M.map F
  have hProb : IsProbabilityMeasure Γ := (Measure.isProbabilityMeasure_map_iff hmF.aemeasurable).mpr inferInstance
  refine ⟨Γ,hProb,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_,?_⟩
  · rw [show Γ = M.map F from rfl,Measure.map_map measurable_fst hmF]
    exact ((measurePreserving_joinColorBlocks_conditioned p D hD E hE).comp hm₁).map_eq
  · rw [show Γ = M.map F from rfl,Measure.map_map measurable_snd hmF]
    exact ((measurePreserving_joinColorBlocks_conditioned p D hD G hG).comp hm₂).map_eq
  · intro i
    have hmR := (measurePreserving_readColors (D i) p).measurable
    have hR : Measurable (fun q : Config × Config => (readColors (D i) q.1,readColors (D i) q.2)) :=
      (hmR.comp measurable_fst).prodMk (hmR.comp measurable_snd)
    refine ⟨hR,?_⟩
    rw [show Γ = M.map F from rfl,Measure.map_map hR hmF]
    have he : (fun q : Config × Config => (readColors (D i) q.1,readColors (D i) q.2)) ∘ F =
        fun x : Z => x.2 i := by
      funext x
      simp only [Function.comp_apply,F,readColors_joinColorBlocks,f₁,f₂]
    rw [he]
    exact ((measurePreserving_eval γ i).comp (measurePreserving_snd : MeasurePreserving Prod.snd M (Measure.pi γ))).map_eq
  · change ∀ᵐ q ∂M.map F, Set.EqOn q.1 q.2 (maskBlock D none)
    apply (ae_map_iff hmF.aemeasurable (measurableSet_eqOutsideBlocks D)).mpr
    refine Eventually.of_forall fun x y hy => ?_
    have he : readColors (maskBlock D none) (F x).1 = readColors (maskBlock D none) (F x).2 := by
      simp only [F,readExterior_joinColorBlocks,f₁,f₂]
    exact congrFun he ⟨y,hy⟩

#print axioms measurePreserving_joinColorBlocks_conditioned
#print axioms exists_conditioned_block_coupling

end KiwiLean.R404.Triangular
