import KiwiLean.R404.RingRoughSignalColours

/-! A common sequence of actual independent critical fields at each
mesh, with every requested path converging in probability. Only
unconditioned positive joint prices are used. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped Classical Topology

variable {E : ℕ → Signal}

theorem recovered (meas : ∀ i k, MeasurableSet (E i k)) (k : ℕ) :
    MeasurePreserving (colours k ∘ sample (joint E k)) uniform (siteLaw critical) := by
  let := joint_prob meas k
  refine MeasurePreserving.comp ⟨colours_measurable k,?_⟩ (sample_law _)
  rw [joint,Measure.map_map (colours_measurable k) (record_measurable meas k),
    show colours k ∘ record E k = id from funext (colours_record E k),Measure.map_id]

theorem bit_faithful (meas : ∀ i k, MeasurableSet (E i k)) (i k : ℕ) :
    ∀ᵐ x ∂uniform, i < k → sample (joint E k) x i = decide
      ((colours k ∘ sample (joint E k)) x ∈ E i k) := by
  let := joint_prob meas k
  refine (sample_law (joint E k)).quasiMeasurePreserving.ae
    (p:=fun v => i < k → v i = decide (colours k v ∈ E i k)) ?_
  exact ae_map_iff (record_measurable meas k).aemeasurable (by
    by_cases h : i < k
    · simp only [h,true_implies]
      have m : Measurable (fun v => decide (colours k v ∈ E i k)) := by
        have eq : (fun v => decide (colours k v ∈ E i k)) =
            (fun v => if colours k v ∈ E i k then true else false) := by
          ext v
          by_cases hv : colours k v ∈ E i k <;> simp [hv]
        rw [eq]
        exact Measurable.ite ((meas i k).preimage (colours_measurable k))
          measurable_const measurable_const
      exact measurableSet_eq_fun (measurable_pi_apply i) m
    simp [h]) |>.mpr (ae_of_all _ fun ω h => by
      rw [colours_record,record,ite_eq_left h];rfl)

theorem read_prices {S : Set Signal} (prices : PositivePrices S)
    (mem : ∀ i, E i ∈ S) (meas : ∀ i k, MeasurableSet (E i k)) (i : ℕ) :
    eventCauchy uniform (fun k => (colours k ∘ sample (joint E k)) ⁻¹' E i k) := by
  let : ∀ k, IsProbabilityMeasure (joint E k) := joint_prob meas
  apply steady_event (fun k => (meas i k).preimage (recovered meas k).measurable)
  filter_upwards [(joint_limit prices mem meas).coordinate i,
    ae_all_iff.mpr (bit_faithful meas i)] with x cv ok
  filter_upwards [cv,eventually_ge_atTop (i+1,i+1)] with p eq big
  rw [ok _ big.1,ok _ big.2] at eq
  rw [mem_preimage,mem_preimage]
  exact decide_eq_true_eq.symm.to_iff.trans (by rw [eq];simp)

#print axioms read_prices
end KiwiLean.R404.GPSRoom.Signals
