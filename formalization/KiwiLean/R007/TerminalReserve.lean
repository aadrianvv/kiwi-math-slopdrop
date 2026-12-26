import KiwiLean.R007.TerminalAtom
/-! The residence of the local atom bound in the argument is important:
an arbitrary test on every variable *except* the reserved terminal
wing can be multiplied by the exact size event without paying more
than the uniform lattice density. This applies to measurable random
outside sizes, including the other wing and any previously drawn noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem reserve_atom_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ν:Measure ℕ) [SFinite ν] (T:Ω→ℕ) (hT:Measurable T)
    (B:Set Ω) (hB:MeasurableSet B) (n:ℕ) (c:ℝ≥0∞)
    (hcap:∀m:ℕ,ν {m}≤c) :
    (μ.prod ν) {z:Ω×ℕ | z.1∈B ∧ T z.1+z.2=n} ≤ c*μ B := by
  let E := {z:Ω×ℕ | z.1∈B ∧ T z.1+z.2=n}
  have me : MeasurableSet E := (hB.preimage measurable_fst).inter
    ((measurableSet_singleton n).preimage ((hT.comp measurable_fst).add measurable_snd))
  change (μ.prod ν) E ≤ _
  rw [Measure.prod_apply me]
  calc
    _ ≤ ∫⁻ x, B.indicator (fun _=>c) x ∂μ := by
      apply lintegral_mono; intro x
      by_cases h : x∈B
      · rw [indicator_of_mem h]
        refine (measure_mono (show (Prod.mk x)⁻¹' E ⊆ {n-T x} from ?_)).trans (hcap _)
        intro y hy
        have hxy : T x+y=n := hy.2
        exact show y=n-T x by omega
      · rw [indicator_of_notMem h]
        have e : (Prod.mk x)⁻¹' E = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro y hy
          exact h hy.1
        simp [e]
    _ = _ := lintegral_indicator_const hB c

/-- Uniform *post-selection* bound on a size fiber with the last
geometric wing still free. No independence is assumed within the
outside variables, and the bound is uniform over the chosen test. -/
theorem terminal_reserved_size {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (T:Ω→ℕ) (hT:Measurable T) (B:Set Ω) (hB:MeasurableSet B)
    (M:ℝ) (hM:0<M) (C:ℝ) (N k:ℕ) (hN:1≤N) (hend:((k+2*N:ℕ):ℝ)≤C*M) (n:ℕ) :
    let r := Real.exp (-C)
    let ν := chargeLaw (k+1) (fun i:Fin (2*N)=>geomSuccess (boltzTilt M hM) (k+i.val))
    (μ.prod ν) {z:Ω×ℕ|z.1∈B ∧ T z.1+z.2=n} ≤
      ENNReal.ofReal ((Real.sqrt (128*Real.pi/r)+(2*Real.pi)*(1/(r/64)^2))/
        ((N:ℝ)*Real.sqrt N*(2*Real.pi)))*μ B := by
  intro r ν
  apply reserve_atom_bound μ ν T hT B hB n
  intro m
  have P := terminal_boltzmann_atom M hM C N k hN hend m
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have D : 0<(N:ℝ)*Real.sqrt N*(2*Real.pi) := by positivity
  have K : ν.real {m} ≤ (Real.sqrt (128*Real.pi/r)+(2*Real.pi)*(1/(r/64)^2))/
        ((N:ℝ)*Real.sqrt N*(2*Real.pi)) := by
    apply (le_div_iff₀ D).mpr
    change _ ≤ Real.sqrt (128*Real.pi/Real.exp (-C))+
       (2*Real.pi)*(1/(Real.exp (-C)/64)^2)
    simpa only [ν,mul_assoc,mul_left_comm,mul_comm] using P
  simpa only [ofReal_measureReal (μ:=ν) (s:={m}) (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal K

#print axioms terminal_reserved_size
end KiwiLean.R007.BlockFourier
