import KiwiLean.R404.StaticAnchor

/-! # Agreement of two weak mesh limits by guarded quad comparisons

The two configurations are generated from the same uniform labels. It
suffices to control the probability of crossing a harder quad while the
other configuration misses a strictly easier quad. This does not require
crossing events to be continuity sets of the limiting laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory GPSMarks
open scoped ENNReal Topology

abbrev TestPair := GPSHereditary.Guard GPSQuad.Robust testFamily

def markedState (R : ℝ) (rp : 0 < R) (p : Bias) (m : Marks) :=
  encode R rp (configuration p m)

def mismatch (g : TestPair) (R : ℝ) (rp : 0 < R) (p q : Bias) : Set Marks :=
  {m | GPSHereditary.alarm g (markedState R rp p m) (markedState R rp q m) ∨
    GPSHereditary.alarm g (markedState R rp q m) (markedState R rp p m)}

theorem guard_agreement {R : ℕ → ℝ} (rp : ∀ i, 0 < R i) {p q : ℕ → Bias} {v u : Law}
    (left : Tendsto (fun n => meshStateLaw (⟨R n,rp n⟩,p n)) atTop (𝓝 v))
    (right : Tendsto (fun n => meshStateLaw (⟨R n,rp n⟩,q n)) atTop (𝓝 u))
    (agree : ∀ g : TestPair, Tendsto (fun n => markLaw (mismatch g (R n) (rp n) (p n) (q n)))
      atTop (𝓝 0)) : v = u := by
  let f (n : ℕ) (m : Marks) := (markedState (R n) (rp n) (p n) m,markedState (R n) (rp n) (q n) m)
  have side (n : ℕ) (b : Bias) : Measurable (markedState (R n) (rp n) b) :=
    (continuous_encode _ _).measurable.comp (measurePreserving_configuration b).measurable
  have mf (n) : Measurable (f n) := (side n _).prodMk (side n _)
  let a : ProbabilityMeasure Marks := ⟨markLaw,inferInstance⟩
  let μ (n : ℕ) := a.map (f n)
  obtain ⟨w,_,j,ij,lim⟩ := isCompact_univ.tendsto_subseq (fun i => mem_univ (μ i))
  have fst : w.map Prod.fst = v := by
    apply tendsto_nhds_unique (((ProbabilityMeasure.continuous_map
      (continuous_fst : Continuous (@Prod.fst State State))).tendsto w).comp lim)
    apply (left.comp ij.tendsto_atTop).congr
    intro i
    apply Subtype.ext
    change (siteLaw (p (j i))).map (encode _ _) = (markLaw.map (f (j i))).map Prod.fst
    rw [Measure.map_map measurable_fst (mf _),← (measurePreserving_configuration _).map_eq,
      Measure.map_map (continuous_encode _ _).measurable (measurePreserving_configuration _).measurable]
    rfl
  have snd : w.map Prod.snd = u := by
    apply tendsto_nhds_unique (((ProbabilityMeasure.continuous_map
      (continuous_snd : Continuous (@Prod.snd State State))).tendsto w).comp lim)
    apply (right.comp ij.tendsto_atTop).congr
    intro i
    apply Subtype.ext
    change (siteLaw (q (j i))).map (encode _ _) = (markLaw.map (f (j i))).map Prod.snd
    rw [Measure.map_map measurable_snd (mf _),← (measurePreserving_configuration _).map_eq,
      Measure.map_map (continuous_encode _ _).measurable (measurePreserving_configuration _).measurable]
    rfl
  have good (g : TestPair) : ∀ᵐ z ∂(w : Measure (State × State)), z ∉ GPSHereditary.guardOpen g := by
    have op := GPSHereditary.isOpen_guardOpen g
    have le (i : ℕ) : (μ i : Measure (State × State)) (GPSHereditary.guardOpen g) ≤
        markLaw (mismatch g (R i) (rp i) (p i) (q i)) := by
      change markLaw.map (f i) _ ≤ _
      rw [Measure.map_apply (mf i) op.measurableSet]
      exact measure_mono fun _ h => GPSHereditary.guardOpen_alarm h
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    apply le_zero_iff.mp
    apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim op).trans
    apply (liminf_le_liminf (Eventually.of_forall fun i => le (j i))).trans
    exact ((agree g).comp ij.tendsto_atTop).liminf_eq.le
  have cnt : Set.Countable {z : GPSQuad.Quad Plane × GPSQuad.Quad Plane |
      z.1 ∈ testFamily ∧ z.2 ∈ testFamily ∧ GPSQuad.Robust z.1 z.2} :=
    (testFamily_countable.prod testFamily_countable).mono (by
      intro x hx
      exact Set.mk_mem_prod hx.1 hx.2.1)
  have : Countable TestPair := cnt.to_subtype
  have eq : ∀ᵐ z ∂(w : Measure (State × State)), z.1 = z.2 := by
    filter_upwards [ae_all_iff.mpr good] with z h
    have inc (x y : State) (miss : ∀ g : TestPair, (x,y) ∉ GPSHereditary.guardOpen g) :
        x.crossed ⊆ y.crossed := by
      intro q yes
      by_contra no
      obtain ⟨r,hr,rq,nr⟩ := GPSHereditary.dense_miss_predecessor testFamily_dense no
      obtain ⟨s,hs,sr,ns⟩ := GPSHereditary.dense_miss_predecessor testFamily_dense nr
      exact miss ⟨(s,r),hs,hr,sr⟩ (Or.inl ⟨⟨q,rq,yes⟩,ns⟩)
    apply GPSHereditary.State.ext_crossed
    apply (inc _ _ h).antisymm
    apply inc
    intro g bad
    exact h g (by rcases bad with bad|bad; exact Or.inr ⟨bad.2,bad.1⟩; exact Or.inl ⟨bad.2,bad.1⟩)
  rw [← fst,← snd]
  exact Subtype.ext (Measure.map_congr eq)

end KiwiLean.R404.Triangular.GPSPlane
