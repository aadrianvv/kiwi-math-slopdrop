import KiwiLean.R007.EndCapSection
import KiwiLean.R007.EndCapRawBudget
import KiwiLean.R007.ShellGeometry
/-! A true pointwise two-end section bound for arbitrary jointly observed
raw cap packets. No constraint at all is made on the record in the caps.
Only the two Gaussian coordinates exported into the center affect the bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
abbrev CenterIndex {ι:Type} (t:ι→ℝ) (T:ℝ) (n:ℕ):Type := {i // ¬⌊endDepth T (t i)⌋₊<n}
theorem center_index_mem {ι:Type} (t:ι→ℝ) {T:ℝ} {n:ℕ} (ht:∀ i,t i∈Icc 0 T)
    (i:CenterIndex t T n):t i.val∈Icc (n:ℝ) (T-n) := by
  have hn:n≤⌊endDepth T (t i.val)⌋₊:=le_of_not_gt i.property
  have hh : (n:ℝ)≤endDepth T (t i.val) :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (endDepth_mem (ht i.val)).1)
  exact ⟨hh.trans (min_le_left _ _),by linarith [hh.trans (min_le_right (t i.val) (T-t i.val))]⟩

theorem endcap_section_of_price {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ) (price:∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T D:ℝ},1≤T → 0≤D → ∀{ι:Type} [Countable ι] (t k:ι→ℝ),
    (∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) →
    P.real {w|∀ i:{i//¬⌊endDepth T (t i)⌋₊<n},J (interior T (t i)) w≤
      k i+D*exp (-(1/2)*endDepth T (t i))} ≤ B*(1+D)^α*P.real {w|∀ i,J (interior T (t i)) w≤k i}):∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀ i,t i∈Icc 0 T)→(∀ i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let tm:=fun i:CenterIndex t T n=>t i.val
    let km:=fun i:CenterIndex t T n=>k i.val
    let R:=sheetRead J (fun i=>packetLoad n (T-n) (tm i))
    ∀ x:((κ⊕Bool)→ℝ),(P.map R).real (Prod.mk x ⁻¹' capTest T n tm km) ≤
      B*(1+exp (n/2:ℝ)*capRadius x)^α*P.real {w|∀i,J (interior T (t i)) w≤k i} := by
  obtain ⟨B,α,bp,ap,G⟩:=price
  refine ⟨(4/3)*B,α,mul_pos (by norm_num) bp,ap,?_⟩
  intro T hT ι κ _ t k u ht hk hu tm km R x
  let L:=sheetRead J (capArgs T n u)
  let μ:=P.map L;let ν:=P.map R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  have : IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 inferInstance
  have hr : 0≤(n:ℝ) := Nat.cast_nonneg _
  have mid(i:CenterIndex t T n):tm i∈Icc (n:ℝ) (T-n):=center_index_mem t ht i
  have floor:(3/4:ℝ)≤μ.real {y:((κ⊕Bool)→ℝ)| |y (.inr false)|<2 ∧ |y (.inr true)|<2} := by
    have ms:MeasurableSet {y:((κ⊕Bool)→ℝ)| |y (.inr false)|<2 ∧ |y (.inr true)|<2} :=
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const).inter
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const)
    rw [measureReal_def,Measure.map_apply ml ms]
    exact two_export_mass law (packetLoad 0 n n) (packetLoad (T-n) T (T-n))
      (packet_boundary_energy 0 n).2 (packet_boundary_energy (T-n) T).1
  apply cap_section_price T (n:ℝ) tm km bp.le ENNReal.toReal_nonneg floor _ x
  intro D hD
  let f:=fun i=>km i+D*exp (-(1/2)*endDepth T (tm i))
  have eq:=marked_cap_test_law (J:=J) law hr tm f u mid hu MeasurableSet.univ
  simp only [Set.preimage_univ,Set.univ_inter] at eq
  have E:=congrArg ENNReal.toReal eq
  exact E.ge.trans (G hT hD t k ht hk)
#print axioms endcap_section_of_price
end KiwiLean.R007.Gaussian
