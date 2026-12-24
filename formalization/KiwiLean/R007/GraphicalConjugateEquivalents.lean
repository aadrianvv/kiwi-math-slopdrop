import KiwiLean.R007.GraphicalRatio
import KiwiLean.R007.EvenOddConjugate
/-! Reduction from the first two sharp probabilities to just one:
an even-degree graphical equivalent yields the all-size conjugate
equivalent with identical exponent and constant, and conversely.
There is no assumed odd-size partition theorem or external
Hardy–Ramanujan asymptotic. The actual universal constant is not
established in this module. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open Switch Filter MeasureTheory ProbabilityTheory Real
open scoped Topology ENNReal

theorem graphical_even_iff_conjugate_all (a C:ℝ):
    Tendsto (fun n:ℕ=>((2*n:ℕ):ℝ)^a*(graphicalProbability (2*n)).toReal) atTop (𝓝 C) ↔
    Tendsto (fun n:ℕ=>(n:ℝ)^a*(conjugateProbability n).toReal) atTop (𝓝 C) := by
  let G:=fun n:ℕ=>(graphicalProbability (2*n)).toReal
  let H:=fun n:ℕ=>(conjugateProbability (2*n)).toReal
  have R:Tendsto (fun n=>G n/H n) atTop (𝓝 1):=graphical_among_conjugate
  have nz:∀ᶠ n:ℕ in atTop, G n/H n ≠ 0:=R.eventually_ne one_ne_zero
  have twice:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr;intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
  constructor
  · intro E
    apply conjugate_even_to_all
    have B:=E.div R one_ne_zero
    rw [div_one] at B
    apply B.congr'
    filter_upwards [nz] with n hn
    obtain ⟨g,h⟩:=div_ne_zero_iff.mp hn
    change (((2*n:ℕ):ℝ)^a*G n)/(G n/H n)=((2*n:ℕ):ℝ)^a*H n
    field_simp [g,h]
  · intro E
    have B:=(E.comp twice).mul R
    rw [mul_one] at B
    apply B.congr'
    filter_upwards [nz] with n hn
    have h: H n≠0:=(div_ne_zero_iff.mp hn).2
    change (((2*n:ℕ):ℝ)^a*H n)*(G n/H n)=((2*n:ℕ):ℝ)^a*G n
    field_simp [h]
#print axioms graphical_even_iff_conjugate_all
end KiwiLean.R007.PartitionSmooth
