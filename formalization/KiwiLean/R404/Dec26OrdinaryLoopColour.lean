import KiwiLean.R404.Dec26OrdinaryGraphSampling
import KiwiLean.R404.Dec26RedEnclosingSource

/-! A red-only graph-law for a padded ordinary cluster observation can
be used for both signs under the *original* coupling. The only required
microscopic symmetry is reversal of the oriented interface ensemble;
even that identity need hold only almost surely. No claim about
continuity of the limiting cluster functional, count or characteristic
of a boundary event. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped Topology
variable {Ω E Y : Type*} [MeasurableSpace Ω] [MetricSpace E] [MetricSpace Y]
    [MeasurableSpace E] [MeasurableSpace Y] [BorelSpace E] [BorelSpace Y]
    [SecondCountableTopology E] [SecondCountableTopology Y] [CompleteSpace E] [CompleteSpace Y]

theorem same_field_from_one_red_graph (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → Config) (mp : ∀ n, MeasurePreserving (F n) μ (siteLaw critical))
    (ν : Measure E) [IsProbabilityMeasure ν] (loops : ℕ → Config → E)
    (ml : ∀ n, Measurable (loops n)) (read : ℕ → Config → Y) (mr : ∀ n, Measurable (read n))
    (X : Ω → E) (mx : Measurable X) (J : E → E) (iso : Isometry J)
    (reverse : ∀ n, ∀ᵐ u ∂siteLaw critical, loops n (flipColors u) = J (loops n u))
    (base : TendstoInMeasure μ (fun n z => loops n (F n z)) atTop X)
    (g : E → Y) (mg : Measurable g)
    (red : TendstoInDistribution (fun n u => (loops n u,read n u)) atTop (fun x => (x,g x))
       (fun _ => siteLaw critical) ν) (c : Bool) :
    TendstoInMeasure μ (fun n z => read n (redRepresentative c (F n z))) atTop
      (fun z => g (if c then X z else J (X z))) := by
  let T (z : Ω) : E := if c then X z else J (X z)
  have mT : Measurable T := by
    cases c
    · exact iso.continuous.measurable.comp mx
    · exact mx
  have coupled : TendstoInMeasure μ (fun n z => loops n (redRepresentative c (F n z))) atTop T := by
    cases c with
    | true => exact base
    | false =>
      have rev : TendstoInMeasure μ (fun n z => J (loops n (F n z))) atTop (fun z => J (X z)) := by
        rw [tendstoInMeasure_iff_dist] at base ⊢
        simpa only [iso.dist_eq] using base
      apply rev.congr_left
      intro n
      exact ((mp n).quasiMeasurePreserving.ae_eq_comp (reverse n)).symm
  exact KiwiLean.R404.OrdinaryGraph.graph_read_after_sampling μ (siteLaw critical) ν
    (fun n u => (loops n u,read n u)) (fun n => (ml n).prodMk (mr n))
    (fun n z => redRepresentative c (F n z)) (literal_red_field_preserving mp c)
    T mT g mg red coupled

#print axioms same_field_from_one_red_graph
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
