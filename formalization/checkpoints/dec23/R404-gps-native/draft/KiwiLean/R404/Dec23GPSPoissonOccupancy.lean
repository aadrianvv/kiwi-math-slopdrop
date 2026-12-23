import KiwiLean.R404.Dec23GPSPoissonVoid
import KiwiLean.R404.Dec23GPSActivatedClocks

/-! Exact finite-cell coupling: in a genuine Poisson-count/iid-samples
cloud the occupied-cell bits of arbitrary disjoint measurable cells are
independent Bernoulli bits, with parameter 1-exp(-mass). This concerns
the entire finite Boolean law, not merely one Laplace readout. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.GPSPoisson

variable {J:Type*} [Fintype J]

def zeros (s:Finset J):Set (J→Bool):={f|∀j∈s,f j=false}

theorem finite_void_ext {μ ν:Measure (J→Bool)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (equal:∀A:Finset J,μ.real (zeros A)=ν.real (zeros A)):μ=ν := by
  let atom (P N:Finset J):Set (J→Bool):={f|(∀i∈P,f i=true) ∧ (∀i∈N,f i=false)}
  have ext (P:Finset J):∀N:Finset J,μ.real (atom P N)=ν.real (atom P N) := by
    induction P using Finset.induction_on with
    | empty => intro N;simpa [atom,zeros] using equal N
    | @insert j P _ IH =>
      intro N
      let S:Set (J→Bool):={f|f j=false}
      have ms:MeasurableSet S:=by
        change MeasurableSet ((fun f:J→Bool=>f j) ⁻¹' ({false}:Set Bool))
        exact (measurable_pi_apply j) (measurableSet_singleton false)
      have del:atom (insert j P) N=atom P N \ S:=by
        ext f;cases h:f j <;> simp [atom,S,h]
      have ins:atom P (insert j N)=atom P N∩S:=by
        ext f;simp only [atom,S,mem_ofPred_eq,Finset.forall_mem_insert,mem_inter_iff];tauto
      have m1:=measureReal_sdiff_add_inter (μ:=μ) (s:=atom P N) ms
      have m2:=measureReal_sdiff_add_inter (μ:=ν) (s:=atom P N) ms
      rw [del];rw [←ins] at m1 m2
      linarith only [m1,m2,IH N,IH (insert j N)]
  apply Measure.ext_of_singleton
  intro f
  let P:Finset J:=Finset.univ.filter (fun j=>f j=true)
  let N:Finset J:=Finset.univ.filter (fun j=>f j=false)
  have pick:atom P N={f}:=by
    ext g
    constructor
    · rintro ⟨lit,off⟩;apply mem_singleton_iff.mpr;funext j
      cases h:f j with
      | false => exact off j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      | true => exact lit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · rintro rfl
      exact ⟨fun _ h=>(Finset.mem_filter.mp h).2,fun _ h=>(Finset.mem_filter.mp h).2⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real {f}=ν.real {f};rw [←pick];exact ext P N

variable {Z:Type*} [MeasurableSpace Z] [Nonempty Z]

def occupancy (E:J→Set Z) (c:Cloud Z) (j:J):Bool:=if c∈avoids (E j) then false else true
omit [Fintype J] [Nonempty Z] in
theorem occupancy_meas (E:J→Set Z) (m:∀j,MeasurableSet (E j)):Measurable (occupancy E):=
  Measurable.of_eval (fun j=>Measurable.ite (measurable_avoids _ (m j)) measurable_const measurable_const)

def hitPriority (μ:FiniteMeasure Z) (A:Set Z):Triangular.GPSMarks.Bias:=
  ⟨1-Real.exp (-(μ:Measure Z).real A),
   sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg)),
   sub_le_self _ (Real.exp_pos _).le⟩

theorem poisson_cell_bits (μ:FiniteMeasure Z) (E:J→Set Z) (m:∀j,MeasurableSet (E j))
    (dis:Pairwise (Disjoint on E)) :
    (actualCloud μ).map (occupancy E)=Measure.pi (fun j=>bernoulliMeasure true false (hitPriority μ (E j))) := by
  apply finite_void_ext
  intro S
  let U:=⋃j∈S,E j
  have E0:occupancy E ⁻¹' zeros S=avoids U := by
    ext c
    have bit (j:J):occupancy E c j=false ↔ c∈avoids (E j):=by
      by_cases a:c∈avoids (E j) <;> simp [occupancy,a]
    change (∀j∈S,occupancy E c j=false) ↔ _
    constructor
    · intro h k hk uk
      obtain ⟨j,hj,yes⟩:=mem_iUnion₂.mp uk
      exact (bit j).mp (h j hj) k hk yes
    · intro h j hj;apply (bit j).mpr
      exact fun k hk yes=>h k hk (mem_iUnion₂.mpr ⟨j,hj,yes⟩)
  have meas:MeasurableSet (zeros S):=(Set.to_countable _).measurableSet
  have mu:MeasurableSet U:=MeasurableSet.iUnion (fun j=>MeasurableSet.iUnion (fun _=>m j))
  rw [map_measureReal_apply (occupancy_meas E m) meas,E0,actual_void μ U mu]
  have sum:(μ:Measure Z).real U=∑j∈S,(μ:Measure Z).real (E j):=
    measureReal_biUnion_finset (fun _ _ _ _ ne=>dis ne) (fun j _=>m j)
  rw [sum,←Finset.sum_neg_distrib,Real.exp_sum]
  change _=((Measure.pi (fun j=>bernoulliMeasure true false (hitPriority μ (E j)))) ((S:Set J).pi (fun _=>{false}))).toReal
  rw [Measure.pi_pi_finset,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro j _
  change _=(bernoulliMeasure true false (hitPriority μ (E j))).real {false}
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) (mem_singleton false)]
  change _=1-(1-Real.exp _);ring

#print axioms poisson_cell_bits
end KiwiLean.R404.GPSPoisson
