import KiwiLean.R404.Dec25CorridorCommonRoomLimit
import KiwiLean.R404.Dec23AreaContinuityLevels
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-! Any measurable limiting observation can be replaced to arbitrarily
small error by a continuous score tested away from its atoms. Thus
transferring an ordinary graph-valued observation from one coupling
does not require the physical event itself to have null frontier. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology Classical

theorem regular_state_test {X:Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν:Measure X) [IsFiniteMeasure ν]
    (U:Set X)(u:MeasurableSet U){ε:ℝ}(ep:0<ε):
    ∃ (f:C(X,ℝ)) (t:ℝ), ν {x|f x=t}=0 ∧ ν.real (errors U {x|f x<t})<ε:=by
  have sm:ENNReal.ofReal (ε/3)≠0:=(ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨A,au,ac,sa⟩:=u.exists_isClosed_sdiff_lt (measure_ne_top ν U) sm
  obtain ⟨B,bu,bc,sb⟩:=u.compl.exists_isClosed_sdiff_lt (measure_ne_top ν Uᶜ) sm
  obtain ⟨f,fa,fb,_⟩:=exists_continuous_zero_one_of_isClosed ac bc
    (Set.disjoint_left.mpr (fun x ha hb=>bu hb (au ha)))
  obtain ⟨t,ht,cut⟩:=UnmarkedArea.common_area_continuity_level ν (fun _:ℕ=>fun x=>f x)
    (fun _=>f.continuous.measurable) (show (0:ℝ)<1 by norm_num)
  refine ⟨f,t,cut 0,?_⟩
  have sub:errors U {x|f x<t}⊆(U\A)∪(Uᶜ\B):=by
    rintro x (⟨h,no⟩|⟨h,no⟩)
    · apply Or.inl;refine ⟨h,fun ha=>no ?_⟩
      change f x < t
      rw [show f x=0 from fa ha]
      exact ht.1
    · apply Or.inr;refine ⟨no,fun hb=>?_⟩
      change f x < t at h
      rw [show f x=1 from fb hb] at h
      exact ht.2.not_gt h
  have price:ν.real (errors U {x|f x<t})≤ν.real (U\A)+ν.real (Uᶜ\B):=
    (measureReal_mono (μ:=ν) sub (measure_ne_top _ _)).trans (measureReal_union_le ..)
  have ra:ν.real (U\A)<ε/3:=ENNReal.toReal_lt_of_lt_ofReal sa
  have rb:ν.real (Uᶜ\B)<ε/3:=ENNReal.toReal_lt_of_lt_ofReal sb
  linarith only [price,ra,rb,ep]

#print axioms regular_state_test
end KiwiLean.R404.GPSRoom
end

