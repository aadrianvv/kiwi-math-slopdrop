import KiwiLean.R404.Dec23ReservoirMarginals
/-! An actual conditional one-reservoir tail is enough for the finite total
cluster tail. No marginal independence, local CLT or product atom enters the inequality. -/
noncomputable section
namespace KiwiLean.R404.ReservoirPartition
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical BigOperators ProbabilityTheory

theorem finite_tail_lower_one_mark {Ω ι:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
    {S:Set Ω} {V:Ω→ℕ∞} (Q:ReservoirPartition μ S V ι) (I:Finset ι) (n:ℕ)
    (J:∀i,Fin (Q.count i)) {a:ℝ}
    (h:∀i∈I,a≤(Q.marginal i (J i)).real {v:ℕ|n≤v}):
    a*(∑i∈I,μ.real (Q.record i))≤μ.real {ω|(n:ℕ∞)≤V ω ∧ V ω≠⊤}:=by
  let T (i:ι):Set Ω:={ω|n≤Q.hiddenMass i (J i) ω}
  let A (i:ι):Set Ω:=Q.record i ∩ T i
  have hm:MeasurableSet {v:ℕ|n≤v}:=(Set.to_countable _).measurableSet
  have am (i:ι):MeasurableSet (A i):=(Q.measurable_record i).inter ((Q.measurable_hidden i (J i)) hm)
  have bd (i:ι) (hi:i∈I):a*μ.real (Q.record i)≤μ.real (A i):=by
    have eq: (Q.marginal i (J i)).real {v:ℕ|n≤v}=(μ[|Q.record i]).real (T i):=
      map_measureReal_apply (Q.measurable_hidden i (J i)) hm
    have factor:=congrArg ENNReal.toReal (cond_mul_eq_inter (Q.measurable_record i) (T i) μ)
    rw [ENNReal.toReal_mul] at factor
    exact (mul_le_mul_of_nonneg_right ((h i hi).trans_eq eq) measureReal_nonneg).trans_eq factor
  have sub (i:ι):A i⊆{ω|(n:ℕ∞)≤V ω ∧ V ω≠⊤}:=by
    intro ω hw
    have fin:ω∈finiteShell S V:=Q.covers ▸ Set.mem_iUnion.mpr ⟨i,hw.1⟩
    have one:Q.hiddenMass i (J i) ω≤∑k,Q.hiddenMass i k ω:=
      Finset.single_le_sum (fun k _=>Nat.zero_le (Q.hiddenMass i k ω)) (Finset.mem_univ _)
    have m:=Q.mass_add i ω hw.1
    have lt:n≤(V ω).toNat:=(show n≤Q.hiddenMass i (J i) ω from hw.2).trans (one.trans (by omega))
    refine ⟨?_,fin.2⟩
    rw [←ENat.natCast_toNat fin.2]
    exact_mod_cast lt
  have dis:(I:Set ι).PairwiseDisjoint A:=fun _ _ _ _ ne=>(Q.disjoint_record ne).mono inter_subset_left inter_subset_left
  calc _ = ∑i∈I,a*μ.real (Q.record i):=Finset.mul_sum ..
       _ ≤ ∑i∈I,μ.real (A i):=Finset.sum_le_sum bd
       _ = μ.real (⋃i∈I,A i):=(measureReal_biUnion_finset dis (fun i _=>am i) (fun _ _=>measure_ne_top μ _)).symm
       _ ≤ _:=measureReal_mono (iUnion₂_subset fun i _=>sub i) (measure_ne_top μ _)

#print axioms finite_tail_lower_one_mark
end KiwiLean.R404.ReservoirPartition
end
