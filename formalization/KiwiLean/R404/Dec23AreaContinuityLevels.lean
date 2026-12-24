import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! All tests are taken at common continuity levels, not at a handpicked
radius where a cluster could charge the boundary. The integrating measure
can include both the random ensemble and an area-sampled site: it need
only be sigma-finite (in fact s-finite). -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set MeasureTheory Real
open scoped ENNReal Classical
variable {Ω:Type*} [MeasurableSpace Ω]

theorem common_area_continuity_level (μ:Measure Ω) [SFinite μ] (f:ℕ→Ω→ℝ) (me:∀j,Measurable (f j))
    {a b:ℝ} (ab:a<b):∃ t∈Ioo a b,∀j:ℕ,μ {ω|f j ω=t}=0:=by
  let B:=fun j:ℕ=>{t:ℝ|0<μ {ω|f j ω=t}}
  have count:(⋃j:ℕ,B j).Countable:=Set.countable_iUnion (fun j=>Measure.countable_meas_level_set_pos (me j))
  have miss:¬Ioo a b⊆⋃j:ℕ,B j:=fun h=>ab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (count.mono h))
  obtain ⟨t,ht,good⟩:=Set.not_subset.mp miss
  refine ⟨t,ht,?_⟩
  intro j
  by_contra nz
  exact good (Set.mem_iUnion.mpr ⟨j,pos_iff_ne_zero.mpr nz⟩)

/-- The inner width may be put between 1/(16h) and 1/(8h),
and the outer width between h and 2h, after excluding all exceptional
levels from countably many statistics of the cluster ensemble. -/
theorem cofinal_good_area_apertures (μ:Measure Ω) [SFinite μ] (f g:ℕ→Ω→ℝ)
    (mf:∀j,Measurable (f j)) (mg:∀j,Measurable (g j)) {h:ℕ} (hp:0<h):
    ∃ β A:ℝ,1/(16*(h:ℝ))<β ∧ β<1/(8*(h:ℝ)) ∧ (h:ℝ)<A ∧ A<2*h ∧
      (∀j:ℕ,μ {ω|f j ω=β}=0) ∧ (∀j:ℕ,μ {ω|g j ω=A}=0):=by
  have hr:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have hl:1/(16*(h:ℝ))<1/(8*(h:ℝ)):=one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨β,lo,good⟩:=common_area_continuity_level μ f mf hl
  obtain ⟨A,big,clear⟩:=common_area_continuity_level μ g mg (show (h:ℝ)<2*h by linarith)
  exact ⟨β,A,lo.1,lo.2,big.1,big.2,good,clear⟩
#print axioms common_area_continuity_level
#print axioms cofinal_good_area_apertures
end KiwiLean.R404.UnmarkedArea
end
