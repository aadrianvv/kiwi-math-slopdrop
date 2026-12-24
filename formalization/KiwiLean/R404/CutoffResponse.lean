import KiwiLean.R404.CutoffLimit
import KiwiLean.R404.CutoffClose

/-! # Critical configurations with a finite set of deletions

At negative tilt the one-time retained state is obtained by
erasing the important sites with independently fired clocks.
Only sites in a finite frame can affect a local crossing test. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set Filter MeasureTheory GPSMarks GPSLocal
open scoped ENNReal Topology Classical

def pool (F : Finset Site) (t : ℕ) (w : Config) : Finset Site :=
  F.filter fun i => physicalArms i t w

def active (F : Finset Site) (t : ℕ) (p : Config × Config) : Finset Site :=
  (pool F t p.1).filter fun i => p.2 i = true

def deleted (B : Finset Site) (w : Config) : Config :=
  fun i => if i ∈ B then false else w i

def after (F : Finset Site) (t : ℕ) (p : Config × Config) :=
  deleted (active F t p) p.1

theorem mem_pool (F : Finset Site) (t : ℕ) (i : Site) :
    MeasurableSet {w | i ∈ pool F t w} := by
  by_cases h : i ∈ F
  · simpa only [pool,Finset.mem_filter,h,true_and] using
      (show MeasurableSet {w | physicalArms i t w} from important_meas i t)
  simp [pool,h]

theorem mem_active (F : Finset Site) (t : ℕ) (i : Site) :
    MeasurableSet {p | i ∈ active F t p} := by
  simp only [active,Finset.mem_filter,Set.ofPred_and]
  have m : MeasurableSet ((fun u : Config => u i) ⁻¹' ({true}:Set Bool)) :=
    (measurable_pi_apply i) (measurableSet_singleton true)
  exact (measurable_fst (mem_pool F t i)).inter (measurable_snd m)

theorem measurable_after (F : Finset Site) (t : ℕ) : Measurable (after F t) := by
  exact Measurable.of_eval fun i => Measurable.ite (mem_active _ _ _) measurable_const
    ((measurable_pi_apply i).comp measurable_fst)

theorem agree (F : Finset Site) (e R : ℝ) :
    ∀ᵐ m ∂markLaw, EqOn
      (signedCut (rate R) (rate_nonneg R) (selected e R) m (-1))
      (after F (microRadius e R) (markFrame (fire R) m)) F := by
  have raw : MeasurePreserving (Prod.snd ∘ splitField) markLaw markLaw :=
    measurePreserving_snd.comp physical_split_field
  filter_upwards [raw.quasiMeasurePreserving.ae (ae_no_ties (fire R))] with m h
  intro i hi
  have hF : i ∈ F := hi
  have no : (splitField m).2 i ≠ fire R := h i
  let p := markFrame (fire R) m
  have act : i ∈ active F (microRadius e R) p ↔
      i ∈ selected e R (splitField m).1 ∧ (splitField m).2 i ≤ fire R := by
    rw [active,Finset.mem_filter,pool,Finset.mem_filter,and_iff_right hF]
    exact and_congr_right (fun _ => decide_eq_true_iff)
  rw [signedCut,after,deleted]
  by_cases arm : i ∈ selected e R (splitField m).1
  · rw [ite_eq_left arm,process_from_split]
    have neg : (-1:ℝ) < 0 := by norm_num
    simp only [signedStep,dite_eq_left neg,neg_neg]
    rcases lt_or_gt_of_ne no with lo|up
    · rw [ite_eq_left (act.mpr ⟨arm,lo.le⟩)]
      exact Bool.and_eq_false_iff.mpr (Or.inr (decide_eq_false (not_le.mpr lo)))
    rw [ite_eq_right (fun h => not_le.mpr up (act.mp h).2)]
    exact (show ((splitField m).1 i && decide (fire R ≤ (splitField m).2 i)) = (splitField m).1 i
      by rw [decide_eq_true up.le,Bool.and_true])
  rw [ite_eq_right arm,ite_eq_right (fun h => arm (act.mp h).1)]
  rfl

theorem response_mass (F : Finset Site) (e : ℝ) (i : ℕ) (E : Set Config)
    (me : MeasurableSet E) (reads : ∀ a b : Config, EqOn a b F → (a ∈ E ↔ b ∈ E)) :
    markLaw.real {m | signedCut (rate (meshRadius i)) (rate_nonneg _) (selected e (meshRadius i))
      m (-1) ∈ E} =
    ((siteLaw half).prod (siteLaw (fire (meshRadius i)))).real
      (after F (microRadius e (meshRadius i)) ⁻¹' E) := by
  rw [← (frame_preserving (fire (meshRadius i))).map_eq,
    map_measureReal_apply (frame_preserving _).measurable (measurable_after _ _ me)]
  rw [measureReal_def,measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [agree F e (meshRadius i)] with m h
  exact propext (reads _ _ h)

#print axioms response_mass
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
