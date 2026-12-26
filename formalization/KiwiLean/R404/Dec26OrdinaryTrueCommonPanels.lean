import KiwiLean.R404.Dec26OrdinaryTrueListWeakLaw
import KiwiLean.R404.Dec26OrdinaryCommonPanelLimit
import KiwiLean.R404.Dec26OrdinaryColourCoding

/-! The *joint* countable, two-colour compactness theorem. Arbitrary
overlapping deterministic room sequences and cutoffs can be read on one
literal microscopic field and share one weakly convergent subsequence,
without either independence or a supplied continuum law. Every limiting
room list is genuinely finite almost surely on that same sample. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory Metric TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.OrdinaryListLimit
open scoped ENNReal Topology Classical
attribute [local instance] coordMeas coordBorel

def sameFieldPanel (V:ℕ→ℕ→Set Site)(f:∀i n,(V i n).Finite)(d:ℕ→ℝ)(c:ℕ→Bool)(n:ℕ)(w:Config)(i j:ℕ):PointCloud :=
  trueRedSequence n (V i n) (f i n) (d i) (redRepresentative (c i) w) j

theorem sameFieldPanel_measurable (V:ℕ→ℕ→Set Site)(f:∀i n,(V i n).Finite)(d:ℕ→ℝ)(c:ℕ→Bool)(n:ℕ) :
    Measurable (sameFieldPanel V f d c n) :=
  Measurable.of_eval (fun i=>(measurable_true_list n (V i n) (f i n) (d i)).comp (red_law (c i)).measurable)

abbrev fullPanelLaw (V:ℕ→ℕ→Set Site)(f:∀i n,(V i n).Finite)(d:ℕ→ℝ)(c:ℕ→Bool)(n:ℕ):ProbabilityMeasure (ℕ→ℕ→PointCloud) :=
  ProbabilityMeasure.map (⟨siteLaw critical,inferInstance⟩:ProbabilityMeasure Config) (sameFieldPanel V f d c n)

theorem true_common_panels (L:ℕ→ℕ)(V:ℕ→ℕ→Set Site)(f:∀i n,(V i n).Finite)
    (board:∀i n,V i n⊆boxAround 0 (L i*(n+1)))(d:ℕ→ℝ)(pos:∀i,0<d i)(c:ℕ→Bool) :
    ∃ (H:ℕ→ℕ) (Q:ProbabilityMeasure (ℕ→ℕ→PointCloud)) (k:ℕ→ℕ),
      StrictMono k ∧ Tendsto ((fullPanelLaw V f d c) ∘ k) atTop (𝓝 Q) ∧
      (∀ i j:ℕ,(Q:Measure (ℕ→ℕ→PointCloud)) ((fun z=>z i) ⁻¹' late cckPad (H i*j)) ≤ ENNReal.ofReal ((H i:ℝ)*(1/2:ℝ)^j)) ∧
      ∀ᵐ z ∂(Q:Measure (ℕ→ℕ→PointCloud)), ∀i,∀ᶠ j in atTop,z i j=cckPad := by
  let S (i:ℕ):=closedBall (0:ℝ×ℝ) (2*L i+2:ℝ) ∪ (cckPad:Set (ℝ×ℝ))
  let B (i:ℕ):= {z : PointCloud | (z:Set (ℝ×ℝ))⊆S i}
  have compact (i):IsCompact (B i) := NonemptyCompacts.isCompact_subsets_of_isCompact
    ((isCompact_closedBall _ _).union cckPad.isCompact)
  let A:= {arr : (ℕ → ℕ → PointCloud) | ∀ i j,arr i j∈B i}
  have meas:MeasurableSet A := by
    rw [show A=⋂i,⋂j,(fun arr:ℕ→ℕ→PointCloud=>arr i j) ⁻¹' B i by ext x; simp [A]]
    exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun j=>(compact i).isClosed.measurableSet.preimage
      ((measurable_pi_apply j).comp (measurable_pi_apply i))))
  have support(n):(fullPanelLaw V f d c n:Measure (ℕ→ℕ→PointCloud)) Aᶜ=0 := by
    change (siteLaw critical).map (sameFieldPanel V f d c n) Aᶜ=0
    rw [Measure.map_apply (sameFieldPanel_measurable V f d c n) meas.compl]
    suffices (sameFieldPanel V f d c n) ⁻¹' Aᶜ=∅ by rw [this,measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    intro w bad
    apply bad
    intro i j
    let x:=redRepresentative (c i) w
    change (serialRead (rawRedBag n (V i n) (f i n) (d i) x) j:Set (ℝ×ℝ))⊆S i
    obtain eq | member := serial_on_or_pad n (V i n) (f i n) (d i) x j
    · rw [eq]; exact subset_union_right
    · exact (all_sites_bounded n (L i) _ _ (board i n) _ x _ member).trans subset_union_left
  obtain ⟨Q,k,hk,weak⟩:=compact_panels (fullPanelLaw V f d c) compact support
  choose H N hpos cap using fun i=>uniform_literal_list_count (L i) (d i) (pos i)
  have pay (i j:ℕ) : ∀ᶠ m in atTop,(fullPanelLaw V f d c (k m):Measure (ℕ→ℕ→PointCloud))
        ((fun z=>z i) ⁻¹' late cckPad (H i*j)) ≤ ENNReal.ofReal ((H i:ℝ)*(1/2:ℝ)^j) := by
    filter_upwards [hk.tendsto_atTop.eventually_ge_atTop (N i)] with m hm
    let n:=k m
    let E := trueRedSequence n (V i n) (f i n) (d i) ⁻¹' late cckPad (H i*j)
    have em : MeasurableSet E := (late_open cckPad _).measurableSet.preimage (measurable_true_list n _ _ _)
    change (siteLaw critical).map (sameFieldPanel V f d c (k m)) ((fun z=>z i) ⁻¹' late cckPad (H i*j)) ≤ _
    rw [Measure.map_apply (sameFieldPanel_measurable V f d c (k m))
      ((late_open cckPad _).measurableSet.preimage (measurable_pi_apply i))]
    change (siteLaw critical) ((redRepresentative (c i)) ⁻¹' E) ≤ _
    rw [(red_law (c i)).measure_preimage em.nullMeasurableSet]
    have sub:E⊆{w|H i*j<(rawRedBag n (V i n) (f i n) (d i) w).carrier.ncard} := by
      rintro w ⟨v,hv,mismatch⟩
      change H i*j < (rawRedBag n (V i n) (f i n) (d i) w).carrier.ncard
      by_contra! h
      exact mismatch (serial_off n _ _ _ w (h.trans hv))
    have cap':=cap i (n+1) (hm.trans (Nat.le_succ n)) (mesh_pos n) (V i n) (f i n) (board i n) j
    rw [← ofReal_measureReal (measure_ne_top (siteLaw critical) E)]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono sub (measure_ne_top _ _)).trans cap')
  exact ⟨H,Q,k,hk,weak,finite_panels_at_limit cckPad H Q ((fullPanelLaw V f d c) ∘ k) weak pay⟩

#print axioms true_common_panels
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end



