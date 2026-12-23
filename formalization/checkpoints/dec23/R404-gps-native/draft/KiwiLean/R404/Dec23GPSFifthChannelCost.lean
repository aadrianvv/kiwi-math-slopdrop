import KiwiLean.R404.Dec23GPSFifthChannel
import KiwiLean.R404.Dec23GPSFiniteRecurrence

/-! Only an actually activated and originally four-armed site is charged.
The three true independent coordinates/regions are its own switch bit,
the critical four arms inside the punctured h-box, and an unmarked
five-arm event in the disjoint annulus beyond r≥h. This defeats the
borderline grid-union cost at the five-arm exponent. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def fiveZone (r t : ℕ) : Set Config := {w|∃σ:Nolin.MixedWord 5,w∈Nolin.relaxedEvent σ r t}
def detEvent (r t : ℕ) : PairEvent :=
    {p|p.2 0=true ∧ physicalArms 0 t p.1 ∧ Nonempty (Detached p.1 r t)}

theorem five_reads {r t : ℕ} {u v : Config} (same : EqOn u v (band 0 r t)) :
    u∈fiveZone r t ↔ v∈fiveZone r t := by
  have move {w z:Config} (eq : EqOn w z (band 0 r t)) : w∈fiveZone r t→z∈fiveZone r t := by
    rintro ⟨σ,⟨H⟩⟩
    refine ⟨σ,⟨{H with colored:=?_}⟩⟩
    intro n x hx
    obtain ⟨a,b,c⟩:=H.colored n x hx
    have mem : x∈band 0 r t := by
      change latticeDist 0 x≤t ∧ ¬ latticeDist 0 x≤r
      rw [latticeDist,sub_zero];omega
    exact ⟨a,b,(eq mem).symm.trans c⟩
  exact ⟨move same,move same.symm⟩

theorem detached_site_cost (p q : Bias) {h r t : ℕ} (h1 : 1≤h) (inside : h≤r) (sep : r+1<t) :
    ((siteLaw p).prod (siteLaw q)).real (detEvent r t)≤
      q.val*(siteLaw p).real {w|physicalArms 0 h w}*(siteLaw p).real (fiveZone r t) := by
  let I:=boxAround (0:Site) h \ {(0:Site)}
  let J:=band (0:Site) r t
  let four : PairEvent := Prod.fst ⁻¹' {w|physicalArms 0 h w}
  let five : PairEvent := Prod.fst ⁻¹' fiveZone r t
  let μ:=(siteLaw p).prod (siteLaw q)
  have fI : I.Finite := (finite_boxAround 0 h).subset sdiff_subset
  have fi : twoReads I four := fun _ _ c _ => physical_congr c
  have fj : twoReads J five := fun _ _ c _ => five_reads c
  have corners : Disjoint ({(0:Site)}:Set Site) I := disjoint_left.mpr fun _ h0 hi=>hi.2 h0
  have outside : Disjoint ({(0:Site)}:Set Site) J := disjoint_left.mpr fun z h0 hj=>hj.2 (by
    rw [mem_singleton_iff.mp h0];simp [boxAround,latticeDist_self])
  have ij : Disjoint I J := disjoint_left.mpr fun z hz hj=>hj.2
    ((show latticeDist 0 z≤h from hz.1).trans inside)
  have sub : detEvent r t⊆(firing 0∩four)∩five := by
    rintro ⟨w,a⟩ ⟨hit,arms,⟨D⟩⟩
    exact ⟨⟨hit,physical_mono h1 (by omega) arms⟩,detached_to_five (h1.trans inside) sep arms D⟩
  have marginal (S:Set Config) : μ.real (Prod.fst ⁻¹' S)=(siteLaw p).real S := by
    change μ.real (S ×ˢ univ)=_
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  refine (measureReal_mono (μ:=μ) sub).trans_eq ?_
  rw [three_zone_price p q (finite_singleton _) fI (finite_band _ _ _) corners outside ij (read_firing _) fi fj,
    site_firing]
  rw [show μ.real four=_ from marginal _,show μ.real five=_ from marginal _]

theorem detached_region_cost (S : Finset Site) (p q : Bias) {h r t : ℕ} (h1 : 1≤h) (inside : h≤r) (sep : r+1<t) :
    ((siteLaw p).prod (siteLaw q)).real {b:Config×Config|∃i∈S,(shiftConfig i b.1,shiftConfig i b.2)∈detEvent r t}≤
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
  have incl : {b:Config×Config|∃i∈S,(shiftConfig i b.1,shiftConfig i b.2)∈detEvent r t} ⊆ ⋃i:S,A i := by
    rintro b ⟨i,hi,act,arm,⟨D⟩⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,⟨act,physical_mono h1 (by omega) arm⟩,detached_to_five (h1.trans inside) sep arm D⟩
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
#print axioms detached_site_cost
#print axioms detached_region_cost
end KiwiLean.R404.Triangular.GPSLocal
