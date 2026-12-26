import KiwiLean.R033.SignedLaplaceWindow

/-! Continuation commutes with addition on its natural domain, and
that domain contains every fixed suffix of the weak limit almost surely. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def laplaceDomain : Set C(ℝ,ℝ) := {y | laplaceObserve (laplaceDecode y) = y}

theorem laplaceDomain_meas : MeasurableSet laplaceDomain :=
  measurableSet_eq_fun (laplaceObserve_cont.measurable.comp laplaceDecode_meas) measurable_id

theorem laplaceObserved_sub (D : ℝ) : laplaceObserved D ⊆ laplaceDomain := by
  rintro _ ⟨y,hy,rfl⟩
  change laplaceObserve (laplaceDecode (laplaceObserve y)) = _
  rw [laplaceDecode_observe (laplaceCompact_sub D hy)]

theorem laplaceFamily_add {u v : C(ℝ,ℝ)} (hu : u ∈ laplaceFamily) (hv : v ∈ laplaceFamily) :
    u+v ∈ laplaceFamily := by
  obtain ⟨_,a,b,_,_,rfl⟩ := mem_iUnion.mp hu
  obtain ⟨_,c,d,_,_,rfl⟩ := mem_iUnion.mp hv
  refine laplaceCompact_sub (max ‖a+c‖ ‖b+d‖)
    ⟨a+c,b+d,le_max_left ..,le_max_right ..,?_⟩
  ext t
  simp only [laplaceRead,ContinuousMap.add_apply,ContinuousMap.coe_mk,add_apply]
  ring

theorem laplaceDecode_add {u v : C(ℝ,ℝ)} (hu : u ∈ laplaceDomain) (hv : v ∈ laplaceDomain) :
    laplaceDecode (u+v) = laplaceDecode u + laplaceDecode v := by
  have E (a b : C(ℝ,ℝ)) : laplaceObserve (a+b) = laplaceObserve a + laplaceObserve b := by
    ext t
    simp [laplaceObserve,mul_add]
  have H := laplaceDecode_observe (laplaceFamily_add (laplaceDecode_mem u) (laplaceDecode_mem v))
  rw [E,show laplaceObserve (laplaceDecode u) = u from hu,
    show laplaceObserve (laplaceDecode v) = v from hv] at H
  exact H

theorem WindowTilt.laplace_support {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {l : ℕ → ℝ} {M : ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowTilt F P 0 l K g M)
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ)) (j : ℕ) :
    ∀ᵐ z ∂(μ : Measure ReverseHistory), z j ∈ laplaceDomain := by
  obtain ⟨C,cn,cost⟩ := p.signed_price
  let Q : Measure ReverseHistory := μ
  let A := reverseAt j ⁻¹' laplaceDomain
  have ma : MeasurableSet A := (reverseAt_continuous j).measurable laplaceDomain_meas
  have zero : Q.real Aᶜ = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    apply le_of_forall_pos_le_add
    intro ε ep
    let D := 1 + C/ε
    have dp : 0 < D := by unfold D; positivity
    have de : C/D ≤ ε := by
      apply (div_le_iff₀ dp).mpr
      unfold D
      field_simp
      linarith
    let B := reverseAt j ⁻¹' laplaceObserved D
    have hb : IsClosed B := (laplaceObserved_closed D).preimage (reverseAt_continuous j)
    have bd : ENNReal.ofReal (1-C/D) ≤ Q B := by
      by_contra! h
      have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak hb
      obtain ⟨n,hn,pr⟩ := ((eventually_lt_of_limsup_lt (hh.trans_lt h)).and (cost j D dp)).exists
      change (P n : Measure ReverseHistory).real Bᶜ ≤ C/D at pr
      rw [measureReal_compl hb.measurableSet,probReal_univ] at pr
      exact hn.not_ge ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
        (sub_le_comm.mp pr))
    have top := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top Q A)).mp
      (bd.trans (measure_mono (preimage_mono (laplaceObserved_sub D))))
    rw [measureReal_compl ma,probReal_univ,zero_add]
    exact (sub_le_comm.mp top).trans de
  exact measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp zero) |>.mono
    (fun z hz => not_not.mp hz)

#print axioms WindowTilt.laplace_support
end KiwiLean.R033
