import KiwiLean.S0003.Fluctuation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.Maps.Proper.Basic

/-! Continuum coverage in path space. With a fixed time horizon the
closed-ball event is closed, and the open-ball event is open when the
target space is compact. This also covers a negative time horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory

variable {M Ω : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]

lemma path_hit_closed (z : M) (t r : ℝ) :
    IsClosed {w : C(ℝ,M) | ∃ s ∈ Icc (0:ℝ) t, dist z (w s) ≤ r} := by
  let V := {p : C(ℝ,M) × Icc (0:ℝ) t | dist z (p.1 p.2.val) ≤ r}
  have cl : IsClosed V := isClosed_le (by fun_prop) continuous_const
  have E : {w : C(ℝ,M) | ∃ s ∈ Icc (0:ℝ) t, dist z (w s) ≤ r} = Prod.fst '' V := by
    ext w
    constructor
    · rintro ⟨s,hs,h⟩
      exact ⟨(w,⟨s,hs⟩),h,rfl⟩
    rintro ⟨⟨v,s⟩,h,rfl⟩
    exact ⟨s.val,s.property,h⟩
  rw [E]
  exact isClosedMap_fst_of_compactSpace V cl

lemma path_cover_closed (M : Type*) [PseudoMetricSpace M] (t r : ℝ) :
    IsClosed (covered (fun w : C(ℝ,M) => ⇑w) t r false) := by
  simp only [covered, Bool.false_eq_true, ite_false, ofPred_forall]
  exact isClosed_iInter fun z => path_hit_closed z t r

lemma path_cover_open (M : Type*) [PseudoMetricSpace M] [CompactSpace M] (t r : ℝ) :
    IsOpen (covered (fun w : C(ℝ,M) => ⇑w) t r true) := by
  let V := {p : C(ℝ,M) × M | ∀ s ∈ Icc (0:ℝ) t, r ≤ dist p.2 (p.1 s)}
  have cl : IsClosed V := by
    simp only [V, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have E : (covered (fun w : C(ℝ,M) => ⇑w) t r true)ᶜ = Prod.fst '' V := by
    ext w
    simp only [mem_compl_iff,covered,mem_ofPred_eq,ite_true,not_forall,not_exists,not_and,
      not_lt]
    constructor
    · rintro ⟨z,h⟩
      exact ⟨(w,z),h,rfl⟩
    rintro ⟨⟨v,z⟩,h,rfl⟩
    exact ⟨z,h⟩
  rw [← isClosed_compl_iff,E]
  exact isClosedMap_fst_of_compactSpace V cl

lemma measurable_vacancy {X : Ω → C(ℝ,M)} (h : Measurable X) (t r : ℝ) (z : M) :
    MeasurableSet (vacancy (fun w => ⇑(X w)) t r z) :=
  ((path_hit_closed z t r).measurableSet.preimage h).compl

lemma measurable_covered [CompactSpace M] {X : Ω → C(ℝ,M)} (h : Measurable X)
    (t r : ℝ) (strict : Bool) :
    MeasurableSet (covered (fun w => ⇑(X w)) t r strict) := by
  cases strict with
  | false => exact (path_cover_closed M t r).measurableSet.preimage h
  | true => exact (path_cover_open M t r).measurableSet.preimage h

end KiwiLean.S0003
