import KiwiLean.P4a.CausalCut

/-! A closed subspace of the driving Hilbert space: those loads whose
realization can be read from the current state by a measurable function. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (Z : Ω → ι → ℝ)

def readable : Submodule ℝ Driving where
  carrier := {x | ∃ g : (ι → ℝ) → ℝ, Measurable g ∧ ⇑(J x) =ᵐ[P] g ∘ Z}
  zero_mem' := by
    refine ⟨fun _ ↦ 0,measurable_const,?_⟩
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro x y ⟨g,hg,hx⟩ ⟨f,hf,hy⟩
    refine ⟨g+f,hg.add hf,?_⟩
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (hx.add hy)
  smul_mem' := by
    rintro c x ⟨g,hg,hx⟩
    refine ⟨c • g,measurable_const.smul hg,?_⟩
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (hx.const_smul c)

theorem readable_closed : IsClosed (readable J Z : Set Driving) := by
  refine IsSeqClosed.isClosed fun x y hx hy ↦ ?_
  have h (n : ℕ) : ∃ g : (ι → ℝ) → ℝ, Measurable g ∧ ⇑(J (x n)) =ᵐ[P] g ∘ Z := hx n
  choose g hg he using h
  have ht := tendstoInMeasure_of_tendsto_Lp ((J.continuous.tendsto y).comp hy)
  obtain ⟨ns,_,ha⟩ := ht.exists_seq_tendsto_ae
  refine ⟨fun z ↦ limsup (fun n ↦ g (ns n) z) atTop,Measurable.limsup (fun n ↦ hg (ns n)),?_⟩
  filter_upwards [ha,ae_all_iff.mpr he] with ω hw hh
  exact (Tendsto.limsup_eq (hw.congr (fun n ↦ hh (ns n)))).symm

theorem readable_of_modes (x : Driving)
    (h : ∀ n : ℕ, lp.single 2 n (x n) ∈ readable J Z) : x ∈ readable J Z := by
  apply (readable_closed J Z).mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
  exact Eventually.of_forall fun s ↦ Submodule.sum_mem _ (fun n _ ↦ h n)

theorem readable_state (u : ι → Causal) (s : ℝ) (i : ι) :
    (u i).load s ∈ readable J (state J u s) :=
  ⟨fun z ↦ z i,measurable_pi_apply i,EventuallyEq.rfl⟩

#print axioms readable_of_modes
end
end KiwiLean.P4a
