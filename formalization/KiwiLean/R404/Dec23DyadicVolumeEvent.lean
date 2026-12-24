import KiwiLean.R404.Dec23FinitePhysicalTail
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
def dyadicFiniteVolumeBand (n:ℕ):Set Config:={ω|(n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<((2*n:ℕ):ℕ∞)}

theorem finite_tail_dyadic_band (p:Icc (0:ℝ) 1) (n:ℕ):
    (siteLaw p).real (dyadicFiniteVolumeBand n)=finiteClusterVolumeTail p n-finiteClusterVolumeTail p (2*n):=by
  let E:=fun m:ℕ=>{ω:Config|(m:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤}
  have me (m:ℕ):MeasurableSet (E m):=measurable_clusterVolume (Set.to_countable {x:ℕ∞|(m:ℕ∞)≤x ∧ x≠⊤}).measurableSet
  have eq:E n=dyadicFiniteVolumeBand n∪E (2*n):=by
    ext ω
    constructor
    · intro hw
      rcases lt_or_ge (clusterVolume ω) ((2*n:ℕ):ℕ∞) with h|h
      · exact Or.inl ⟨hw.1,h⟩
      · exact Or.inr ⟨h,hw.2⟩
    · rintro (h|h)
      · exact ⟨h.1,ne_top_of_lt (h.2.trans_le le_top)⟩
      · have le:(n:ℕ∞)≤((2*n:ℕ):ℕ∞):=by exact_mod_cast (show n≤2*n by omega)
        exact ⟨le.trans h.1,h.2⟩
  have dis:Disjoint (dyadicFiniteVolumeBand n) (E (2*n)):=Set.disjoint_left.mpr fun _ h h'=>not_lt_of_ge h'.1 h.2
  have U:finiteClusterVolumeTail p n=(siteLaw p).real (dyadicFiniteVolumeBand n)+finiteClusterVolumeTail p (2*n):=by
    change (siteLaw p).real (E n)=_
    exact (congrArg (fun s=>(siteLaw p).real s) eq).trans (measureReal_union dis (me _) (measure_ne_top _ _) (measure_ne_top _ _))
  linarith

#print axioms finite_tail_dyadic_band
end KiwiLean.R404.Triangular.RecordCross
end
