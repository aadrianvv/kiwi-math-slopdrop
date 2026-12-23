import KiwiLean.S0012.SpineUniversalAffinity
import KiwiLean.S0012.SpineUniformAdapter
import KiwiLean.S0012.PowerLogSquare

/-! Exact finite-extra-power half of S0012 with the actual limit-uniform
reference measure from the normalized population process. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem finite_power_actual_uniform_dimension_drop
    (m ε : ℝ) (hm : 1<m) (hε : 0<ε)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hL : ∀ᵐ k ∂ν,1≤k) (hK : offspringPower ν ε≠∞)
    (M : Tree→Measure BoundaryRay) [∀ T,IsProbabilityMeasure (M T)]
    (hMM : ∀ v,Measurable (fun T => M T (addressCone v)))
    (hMS : ∀ᵐ T ∂gw ν,M T (treeBoundary T)ᶜ=0)
    (hMC : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      M T (B∩addressCone v)=M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B))
    (hne : ¬∀ᵐ T ∂gw ν,M T=limitUniform m T) :
    ∃ d : ℝ≥0, (d:ℝ)<Real.log m ∧ ∀ᵐ T ∂gw ν,∃ B : Set BoundaryRay,
      MeasurableSet B ∧ M T Bᶜ=0 ∧ dimH B≤d := by
  let w:=popLimit m
  let U:=limitUniform m
  have hw : Measurable w := measurable_popLimit m
  have mp : 0<m := zero_lt_one.trans hm
  have hWp : ∀ T,0≤w T := popLimit_nonnegative m mp
  have hlog := power_implies_log_square ν ε hε hK
  have ν0 : ν {0}=0 := by
    have H : ∀ᵐ k ∂ν,k∉({0}:Set ℕ) := hL.mono fun k hk=>by simp; omega
    simpa using ae_iff.mp H
  have ν1 : ν.real {1}<1 := by
    refine lt_of_le_of_ne measureReal_le_one ?_
    intro he
    have H : ν {1}=1 := by
      have E := congrArg ENNReal.ofReal he
      simpa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top ν {1})] using E
    have Hc : ν ({1}:Set ℕ)ᶜ=0 := by rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),H,measure_univ,tsub_self]
    have hc : ν (Set.Ici 2)=0 := measure_mono_null (fun k hk=>by
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]; exact fun e=>by subst k; norm_num at hk) Hc
    exact offspring_branches ν hm hmean hc
  obtain ⟨hI,hEW,hGood⟩:=normalized_population_law ν hm hmean hL hlog
  let η:=min ε 1
  have hη : 0<η := lt_min hε zero_lt_one
  have hη' : η≤1 := min_le_right _ _
  have hKη := smaller_offspring_power_finite ν ε η hε hη (min_le_left _ _) hK
  have hlim : ∀ᵐ T ∂gw ν,Tendsto (fun n=>population m n T) atTop (𝓝 (w T)) :=
    hGood.mono fun T h=>by simpa using h.2 []
  have hW:=popLimit_power_finite ν m η hm hmean hη hη' hKη hlim
  have hP : ∀ᵐ T ∂gw ν,∀ v,Legal T v→0<w (below T v) :=
    hGood.mono fun T h v _=>(h.1 v).1
  have hwp : ∀ᵐ T ∂gw ν,0<w T := hP.mono fun T h=>by simpa using h [] (legal_nil T)
  have hSmooth : ∀ᵐ T ∂gw ν,∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i])) := by
    filter_upwards [hGood] with T ht
    intro v hv
    have H := (ht.1 v).2
    exact (by rw [eq_div_iff mp.ne'] at H; simpa [mul_comm] using H)
  have hRootSmooth : ∀ᵐ T ∂gw ν,m*w T=∑ i∈Finset.range (T []),w (below T [i]) := hSmooth.mono fun T h=>by simpa using h [] (legal_nil T)
  have hS0:=generation_smoothing_depth ν w hw m hRootSmooth
  let S : Set Tree := {T|∀ k,generationTestReal T k w=m^k*w T}
  have hS : MeasurableSet S := by
    have E : S=⋂ k : ℕ,{T|generationTestReal T k w=m^k*w T} := by ext T; simp [S]
    rw [E]
    exact MeasurableSet.iInter fun k=>measurableSet_eq_fun (measurable_generationTestReal k hw) (hw.const_mul _)
  have H := ae_every_legal_descendant ν S hS hS0
  have hSum : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v) := by
    filter_upwards [H] with T ht
    intro v hv
    exact ht v.length v ((mem_level T v.length v).mpr ⟨rfl,hv⟩)
  have hUS : ∀ᵐ T ∂gw ν,U T (treeBoundary T)ᶜ=0 :=
    hGood.mono fun T h=>limitUniform_supported m mp T h.1
  have hUC : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      U T (B∩addressCone v)=U T (addressCone v)*U (below T v) (prependRay v ⁻¹' B) :=
    ae_of_all _ fun T v _ B hB=>limitUniform_consistency m T v B hB
  have hUniform : ∀ᵐ T ∂gw ν,∀ n (v : LevelVertex T n),levelMass (U T) T n v=w (below T v.val)/(m^n*w T) := by
    filter_upwards [hGood] with T ht
    intro n v
    obtain ⟨hl,hh⟩:=(mem_level T n v.val).mp v.property
    have H:=limitUniform_cone mp ht.1 v.val hh
    unfold levelMass Measure.real U
    rw [H,hl,ENNReal.toReal_ofReal (div_nonneg (hWp _) (mul_nonneg (pow_nonneg mp.le _) (hWp T)))]
  obtain ⟨c,hc,hAffinity⟩:=actual_exponential_affinity ν w hw hWp hwp hI hEW m η hm hη hη' hmean
    hKη hW hSmooth hP hSum M U hMM (measurable_limitUniform_cone m) hMS hUS hMC hUC hUniform hne
  exact universal_drop_from_exponential_affinity ν w hw hWp hwp ν0 ν1 m hm hmean
    (hRootSmooth.mono fun T h=>by simpa [forest] using h) M U hMS hUniform c hc hAffinity

#print axioms finite_power_actual_uniform_dimension_drop
end
end KiwiLean.S0012
