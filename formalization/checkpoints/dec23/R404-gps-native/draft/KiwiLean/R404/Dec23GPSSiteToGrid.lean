import KiwiLean.R404.Dec23GPSMultiTimeClocks

/-! Earliest occupied time of a whole fixed grid cell. This reduction neither
assigns independent bits at successive times nor discards repeated arrivals.
Given the unmarked initial readout, one independent uniform suffices per
cell (or per sign and cell), at all observation times simultaneously. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Classical
namespace KiwiLean.R404.GPSPoisson
open Triangular.GPSMarks
variable {J L I Z:Type*} [Fintype J] [Fintype L] [MeasurableSpace Z] [Nonempty Z]

def timedCell (E:J→Set Z) (τ:J→Bias) (j:J):Set (Z×Bias):=E j ×ˢ Iic (τ j)
def cellArrival (E:J→Set Z) (c:Cloud (Z×Bias)) (j:J) (t:Bias):Bool:=occupancy (timedCell E (fun _=>t)) c j
def cellTurn (m:FiniteMeasure Z) (E:J→Set Z) (u:J→Bias) (j:J) (t:Bias):Bool:=
  threshold (activatedBias ((m:Measure Z).real (E j)) t measureReal_nonneg t.property.1) (u j)

omit [Fintype J] [Nonempty Z] in
theorem timedCell_mass (m:FiniteMeasure Z) (E:J→Set Z) (τ:J→Bias) (j:J):
    (timed m:Measure (Z×Bias)).real (timedCell E τ j)=(m:Measure Z).real (E j)*(τ j:ℝ):=by
  change ((m:Measure Z).prod (volume:Measure Bias)).real (E j ×ˢ Iic (τ j))=_
  rw [measureReal_prod_prod,measureReal_def (μ:=volume),unitInterval.volume_Iic,
    ←unitInterval.coe_toNNReal (τ j),ENNReal.ofReal_coe_nnreal,ENNReal.coe_toReal]

theorem cell_clock_process (m:FiniteMeasure Z) (E:J→Set Z) (me:∀j,MeasurableSet (E j))
    (dis:Pairwise (Disjoint on E)) (τ:L→Bias):
    (actualCloud (timed m)).map (allAt (cellArrival E) τ)=
      (Measure.pi (fun _:J=>(volume:Measure Bias))).map (allAt (cellTurn m E) τ):=by
  have mE (v:J→Bias) (j:J):MeasurableSet (timedCell E v j):=(me j).prod measurableSet_Iic
  have dE (v:J→Bias):Pairwise (Disjoint on timedCell E v):=
    fun i j ne=>Set.disjoint_left.mpr fun _ x y=>Set.disjoint_left.mp (dis ne) x.1 y.1
  apply all_laws_of_heterogeneous
  · intro j t;exact (measurable_pi_apply j).comp (occupancy_meas _ (mE (fun _=>t)))
  · intro j t;exact (measurable_threshold _).comp (measurable_pi_apply j)
  · intro c j t u le hit
    have H:c∉avoids (timedCell E (fun _=>t) j):=by
      intro N;exact Bool.false_ne_true (by simpa only [cellArrival,occupancy,ite_eq_left N] using hit)
    apply ite_eq_right
    intro N;apply H;intro k hk mem;exact N k hk ⟨mem.1,mem.2.trans le⟩
  · intro w j t u le hit
    change threshold _ _=true at hit ⊢
    simp only [threshold,decide_eq_true_eq] at hit ⊢
    exact hit.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left le measureReal_nonneg))) 1)
  · intro v
    change (actualCloud (timed m)).map (occupancy (timedCell E v))=(Measure.pi _).map _
    rw [poisson_cell_bits _ _ (mE v) (dE v)]
    let p:=fun j=>activatedBias ((m:Measure Z).real (E j)) (v j) measureReal_nonneg (v j).property.1
    have eq (j:J):hitPriority (timed m) (timedCell E v j)=p j:=by
      apply Subtype.ext;change 1-Real.exp (-_)=1-Real.exp (-_);rw [timedCell_mass]
    change _=(Measure.pi _).map (fun u j=>threshold (p j) (u j))
    rw [Measure.pi_map_pi (fun j=>(measurable_threshold (p j)).aemeasurable)]
    simp_rw [eq,(measurePreserving_threshold _).map_eq]

def cellPoints (tag:I→J) (z:I→Z) (j:J):Set Z:={p|∃i,tag i=j ∧ p=z i}

omit [Fintype J] [MeasurableSpace Z] [Nonempty Z] in
theorem cell_union_exact (tag:I→J) (z:I→Z) (c:Cloud (Z×Bias)) (j:J) (t:Bias):
    cellArrival (cellPoints tag z) c j t=true ↔ ∃i,tag i=j ∧ arrived z c i t=true:=by
  have hit {A:Set (Z×Bias)}:c∉avoids A ↔ ∃k<c.1,c.2 k∈A:=by
    constructor
    · intro H;by_contra no;apply H;intro k hk mem;exact no ⟨k,hk,mem⟩
    · rintro ⟨k,hk,mem⟩ H;exact H k hk mem
  have yes {K:Type*} (P:K→Set (Z×Bias)) (i:K):
      occupancy P c i=true ↔ ∃k<c.1,c.2 k∈P i:=by
    by_cases H:c∈avoids (P i)
    · simp [occupancy,H,←hit]
    · simp [occupancy,H,←hit]
  constructor
  · intro h
    obtain ⟨k,hk,⟨⟨i,tagI,loc⟩,time⟩⟩:=(yes (timedCell (cellPoints tag z) (fun _=>t)) j).mp h
    exact ⟨i,tagI,(yes (siteCell z (fun _=>t)) i).mpr ⟨k,hk,loc,time⟩⟩
  · rintro ⟨i,tagI,active⟩
    obtain ⟨k,hk,loc,time⟩:=(yes (siteCell z (fun _=>t)) i).mp active
    exact (yes (timedCell (cellPoints tag z) (fun _=>t)) j).mpr ⟨k,hk,⟨i,tagI,loc⟩,time⟩

#print axioms cell_clock_process
#print axioms cell_union_exact
end KiwiLean.R404.GPSPoisson
