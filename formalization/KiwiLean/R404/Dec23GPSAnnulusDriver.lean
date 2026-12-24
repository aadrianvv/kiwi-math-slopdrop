import KiwiLean.R404.Dec23SquareAmplitudeFromGPS
import KiwiLean.R404.Dec23GPSSignedUnmarkedDriver
import KiwiLean.R404.Dec23GPSSharpRate

/-! The two-sided uncolored driving law for the *actual* fixed-annulus
pivotal measure of GPS, Eq. (4.2). The disk arm prior and the raw fixed
annulus weak/moment input supply the square normalization; there is no
extra shape ratio, marked measure, intensity convergence, or condition
on unrelated sites. The initial critical field and both directional
clocks are the explicit physical extension. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory Function Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.Triangular.PivotalTest
open KiwiLean.R398.Arm Clock GPSBump GPSMarks
local instance : MeasurableSpace (FiniteMeasure ℂ):=borel _
local instance : BorelSpace (FiniteMeasure ℂ):=⟨rfl⟩

def annulusMask (R : ℝ) (i : Site) : Set Config := if i∈faceSites R then important i R else ∅
theorem annulus_measurable (R : ℝ) (i : Site) : MeasurableSet (annulusMask R i) := by
  by_cases hi : i∈faceSites R
  · simpa only [annulusMask,ite_eq_left hi] using (measurable_important hi)
  · simp [annulusMask,hi]
theorem mask_atoms (R : ℝ) : pivots (faceSites R) (atomScale R) (mesh R) (annulusMask R) =
    pivots (faceSites R) (atomScale R) (mesh R) (fun x => important x R) := by
  funext w
  apply congrArg (selectAtoms (faceSites R) (atomScale R) (mesh R))
  funext i
  simp [siteBits,annulusMask,i.property]

def signedAnnulus (R T : ℝ) (hT : 0≤T) (φ ψ : ℂ →ᵇ ℝ) :=
  let q := activatedBias (atomScale R).val T (atomScale R).property hT
  signedLaplace (faceSites R) (pulse (annulusMask R) q (mesh R) φ) (pulse (annulusMask R) q (mesh R) ψ)

/-- Along EVERY real mesh sequence, including arbitrary coarse starting
prefixes, and for EVERY physical time window and pair of spatial tests. -/
theorem signed_annulus_driver {D : ℝ → Set Site} {C d : ℝ}
    (disk : DiskInput D C d) (gps : FixedAnnularGPS) :
    ∃ ν : ProbabilityMeasure (FiniteMeasure ℂ), Tendsto law atTop (𝓝 ν) ∧
      ∀ (T : ℝ) (hT : 0≤T) (φ ψ : ℂ →ᵇ ℝ) (nf : ∀z,0≤φ z) (ng : ∀z,0≤ψ z)
        (R : ℕ → ℝ), Tendsto R atTop atTop →
        Tendsto (fun n => signedAnnulus (R n) T hT φ ψ) atTop
          (𝓝 (∫ m, Real.exp (-(T*evaluate (deficit φ nf+deficit ψ ng) m)) ∂(ν:Measure (FiniteMeasure ℂ)))) := by
  obtain ⟨ν,weak⟩ := gps.weak
  obtain ⟨a,pos,sharp⟩ := square_amplitude_from_raw_gps disk gps
  obtain ⟨good,small⟩ := GPSPoisson.sharp_rate pos sharp
  obtain ⟨lo,hlo⟩ := eventually_atTop.1 good
  refine ⟨ν,weak,?_⟩
  intro T hT φ ψ nf ng R inf
  let X n := max (R n) lo
  have same : X=ᶠ[atTop] R := (inf.eventually_ge_atTop lo).mono (fun n h => max_eq_left h)
  have fine : Tendsto X atTop atTop := inf.congr' same.symm
  have w : Tendsto (fun n => criticalFieldLaw.map
      (pivots (faceSites (X n)) (atomScale (X n)) (mesh (X n)) (annulusMask (X n)))) atTop (𝓝 ν) := by
    apply (weak.comp fine).congr
    intro n
    rw [mask_atoms]
    rfl
  have L := signed_unmarked_driver (fun n => faceSites (X n)) (fun n => atomScale (X n))
    (fun n => NNReal.coe_pos.mp (hlo (X n) (le_max_right _ _))) (small.comp fine) hT
    (fun n => mesh (X n)) (fun n => annulusMask (X n)) (fun _ _ => annulus_measurable _ _) ν w φ ψ nf ng
  refine L.congr' ?_
  filter_upwards [same] with n hn
  change signedAnnulus (X n) T hT φ ψ=signedAnnulus (R n) T hT φ ψ
  rw [hn]

#print axioms signed_annulus_driver
end KiwiLean.R404.Triangular.PivotalTest
