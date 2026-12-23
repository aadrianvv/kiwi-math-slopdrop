import KiwiLean.R404.Dec23GPSFifthChannelCost

/-! A union bound for actual switch-collar failure. The probability of a fifth arm is charged only at an activated initial four-arm site, not at every cell in an unmarked spatial grid. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem fifth_at_marked_sites (S : Finset Site) (p q : Bias) {h r t : ℕ} (h1 : 1≤h) (inside : h≤r) (sep : r+1<t) :
    ((siteLaw p).prod (siteLaw q)).real {b:Config×Config|∃i∈S,(shiftConfig i b.1,shiftConfig i b.2)∈{a:Config×Config|a.2 0=true ∧ physicalArms 0 t a.1 ∧ a.1∈fiveZone r t}}≤
      (S.card:ℝ)*(q.val*(siteLaw p).real {w|physicalArms 0 h w}*(siteLaw p).real (fiveZone r t)) := by
  -- Apply shifts only to the measurable dominating three-zone event; no
  -- measurability assumption on an existential cluster geometry is needed.
  let E:PairEvent:=(firing 0∩Prod.fst ⁻¹' {w|physicalArms 0 h w})∩Prod.fst ⁻¹' fiveZone r t
  have mE : MeasurableSet E := by
    have own:MeasurableSet (firing 0) := by
      change MeasurableSet ((fun b:Config×Config=>b.2 0) ⁻¹' ({true}:Set Bool))
      exact ((measurable_pi_apply (0:Site)).comp measurable_snd) (measurableSet_singleton true)
    have vfive:fiveZone r t=⋃w:Nolin.MixedWord 5,Nolin.relaxedEvent w r t := by ext;exact mem_iUnion.symm
    exact (own.inter (measurable_fst (important_meas 0 h))).inter
      (measurable_fst (vfive ▸ MeasurableSet.iUnion (fun w=>Nolin.relaxed_measurable w r t)))
  let μ:=(siteLaw p).prod (siteLaw q)
  let A (i:Site):=Prod.map (shiftConfig i) (shiftConfig i) ⁻¹' E
  have incl : {b:Config×Config|∃i∈S,(shiftConfig i b.1,shiftConfig i b.2)∈{a:Config×Config|a.2 0=true ∧ physicalArms 0 t a.1 ∧ a.1∈fiveZone r t}} ⊆ ⋃i:S,A i := by
    rintro b ⟨i,hi,act,arm,five⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,⟨act,physical_mono h1 (by omega) arm⟩,five⟩
  have shift (i:Site):μ.real (A i)=μ.real E := by
    have mp:=(measurePreserving_shiftConfig p i).prod (measurePreserving_shiftConfig q i)
    unfold A;rw [←map_measureReal_apply mp.measurable mE,mp.map_eq]
  have dp : μ.real E=q.val*(siteLaw p).real {w|physicalArms 0 h w}*(siteLaw p).real (fiveZone r t) := by
    let I:=boxAround (0:Site) h \ {(0:Site)}
    let J:=band (0:Site) r t
    have i : I.Finite:=(finite_boxAround 0 h).subset sdiff_subset
    have a : Disjoint ({(0:Site)}:Set Site) I:=disjoint_left.mpr fun _ a b=>b.2 a
    have b : Disjoint ({(0:Site)}:Set Site) J:=disjoint_left.mpr fun z a b=>b.2 (by
      rw [mem_singleton_iff.mp a];simp [boxAround,latticeDist_self])
    have c:Disjoint I J:=disjoint_left.mpr fun z a b=>b.2 ((show latticeDist 0 z≤h from a.1).trans inside)
    have four:twoReads I (Prod.fst ⁻¹' {w|physicalArms 0 h w}):=fun _ _ x _=>physical_congr x
    have five:twoReads J (Prod.fst ⁻¹' fiveZone r t):=fun _ _ x _=>five_reads x
    unfold E;rw [three_zone_price p q (finite_singleton _) i (finite_band _ _ _) a b c (read_firing _) four five,site_firing]
    have m (W:Set Config): μ.real (Prod.fst ⁻¹' W)=(siteLaw p).real W:=by
      change μ.real (W ×ˢ univ)=_;rw [measureReal_prod_prod,probReal_univ,mul_one]
    rw [m,m]
  refine ((measureReal_mono (μ:=μ) incl).trans (measureReal_iUnion_fintype_le _)).trans_eq ?_
  simp only [shift,dp,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
#print axioms fifth_at_marked_sites
end KiwiLean.R404.Triangular.GPSLocal
