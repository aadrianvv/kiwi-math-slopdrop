import KiwiLean.R404.Dec23GPSPoissonOccupancy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! No null boundary assertion for a random marked network: expose the
finitely many cell-occupancy uniforms independently of the unmarked initial
geometry. For every fixed finite grid truth table, including an arbitrary
changing collection of initially observed bits, this gives the actual
Poisson probabilities and their limit, even at zero or vanishing masses. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular.GPSMarks
variable {J:Type*} [Fintype J] {Z:Type*} [MeasurableSpace Z] [Nonempty Z]

def sharedBits (p:J→Bias) (u:J→Bias) (j:J):Bool:=threshold (p j) (u j)

theorem grid_shared_law (m:FiniteMeasure Z) (E:J→Set Z) (me:∀j,MeasurableSet (E j)) (dis:Pairwise (Disjoint on E)):
    (actualCloud m).map (occupancy E)=(Measure.pi (fun _:J=>(volume:Measure Bias))).map (sharedBits (fun j=>hitPriority m (E j))):=by
  rw [poisson_cell_bits _ _ me dis]
  change _=(Measure.pi _).map (fun u i=>threshold _ (u i))
  rw [Measure.pi_map_pi (fun i=>(measurable_threshold (hitPriority m (E i))).aemeasurable)]
  simp_rw [(measurePreserving_threshold _).map_eq]

theorem shared_eventually {K:Type*} {l:Filter K} (p:K→J→Bias) (q:J→Bias)
    (conv:∀j,Tendsto (fun n=>(p n j:ℝ)) l (𝓝 (q j:ℝ))):
    ∀ᵐ u ∂Measure.pi (fun _:J=>(volume:Measure Bias)),∀ᶠ n in l,sharedBits (p n) u=sharedBits q u:=by
  have away:∀ᵐ u ∂Measure.pi (fun _:J=>(volume:Measure Bias)),∀j,u j≠q j:=
    ae_all_iff.mpr (fun j=>Measure.ae_eval_ne (fun _:J=>(volume:Measure Bias)) j (q j))
  filter_upwards [away] with u hu
  have coord (j:J):∀ᶠ n in l,sharedBits (p n) u j=sharedBits q u j:=by
    rcases (hu j).lt_or_gt with lo|hi
    · have h: (u j:ℝ)<q j:=lo
      filter_upwards [(conv j).eventually (eventually_gt_nhds h)] with n en
      exact (decide_eq_true (show u j≤p n j from en.le)).trans (decide_eq_true lo.le).symm
    · have h: (q j:ℝ)<u j:=hi
      filter_upwards [(conv j).eventually (eventually_lt_nhds h)] with n en
      exact (decide_eq_false (show ¬u j≤p n j from en.not_ge)).trans (decide_eq_false hi.not_ge).symm
  filter_upwards [Filter.eventually_all.mpr coord] with n H;exact funext H

theorem grid_kernel_limit {l:Filter ℕ} [l.IsCountablyGenerated]
    (M:ℕ→FiniteMeasure Z) (m:FiniteMeasure Z) (E:J→Set Z) (me:∀j,MeasurableSet (E j)) (dis:Pairwise (Disjoint on E))
    (mass:∀j,Tendsto (fun n=>(M n:Measure Z).real (E j)) l (𝓝 ((m:Measure Z).real (E j))))
    (G:ℕ→Set (J→Bool)) (g:Set (J→Bool)) (table:∀ᶠ n in l,G n=g):
    Tendsto (fun n=>(actualCloud (M n)).real (occupancy E ⁻¹' G n)) l
      (𝓝 ((actualCloud m).real (occupancy E ⁻¹' g))):=by
  let V:=Measure.pi fun _:J=>(volume:Measure Bias)
  let p:=fun (H:FiniteMeasure Z) (j:J)=>hitPriority H (E j)
  let read (H:FiniteMeasure Z) (B:Set (J→Bool)) (u:J→Bias):ℝ:=B.indicator 1 (sharedBits (p H) u)
  have measureB (H:FiniteMeasure Z):Measurable (sharedBits (p H)):=Measurable.of_eval (fun j=>(measurable_threshold _).comp (measurable_pi_apply j))
  have ev (B:Set (J→Bool)):MeasurableSet B:=(Set.to_countable _).measurableSet
  have eq (H:FiniteMeasure Z) (B:Set (J→Bool)):(actualCloud H).real (occupancy E ⁻¹' B)=∫u,read H B u ∂V:=by
    rw [←map_measureReal_apply (occupancy_meas E me) (ev B),grid_shared_law H E me dis,map_measureReal_apply (measureB H) (ev B),←integral_indicator_one ((measureB H) (ev B))]
    apply integral_congr_ae (Eventually.of_forall (fun u=>?_))
    by_cases h:sharedBits (p H) u∈B <;> simp [read,h,p,mem_preimage] at *
  simp_rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _:J→Bias=>(1:ℝ))
  · exact Eventually.of_forall (fun n=>(measurable_const.indicator (ev (G n)) |>.comp (measureB (M n))).aestronglyMeasurable)
  · apply Eventually.of_forall;intro n;apply Eventually.of_forall;intro u
    by_cases h:sharedBits (p (M n)) u∈G n <;> simp [read,h]
  · exact integrable_const 1
  · have pc (j:J):Tendsto (fun n=>(p (M n) j:ℝ)) l (𝓝 (p m j:ℝ)):=tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp (mass j).neg)
    filter_upwards [shared_eventually (fun n=>p (M n)) (p m) pc] with u good
    apply tendsto_const_nhds.congr';filter_upwards [good,table] with n bits law
    simp only [read,bits,law]

#print axioms grid_shared_law
#print axioms shared_eventually
#print axioms grid_kernel_limit
end KiwiLean.R404.GPSPoisson
