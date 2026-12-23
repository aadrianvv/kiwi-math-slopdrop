import KiwiLean.R404.Dec23GPSAlternatingWindow

/-! Reduction from local pivotal risks at every physical site to a *single*
true two-field developing/initial four-arm price at the origin. Both
activations and base colors are shifted by actual measure preservation. -/
noncomputable section
open Real Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks
theorem physical_shift (x i : Site) (t : ℕ) (u : Config) :
    physicalArms (x+i) t u ↔ physicalArms i t (shiftConfig x u) := by
  have E : shiftConfig (x+i) u=shiftConfig i (shiftConfig x u) := by
    funext j;change u ((x+i)+j)=u (x+(i+j));rw [add_assoc]
  let P (v : Config) := ∃ A : Clock.Threads v {z | latticeDist 0 z=t},∀n,A.region n⊆boxAround 0 t
  exact (congrArg P E).to_iff
theorem developing_shift (x i : Site) (t : ℕ) (w act : Config) :
    developing (x+i) t w act ↔ developing i t (shiftConfig x w) (shiftConfig x act) := by
  have transport (p j : Site) (u v : Config) : developing (p+j) t u v →
      developing j t (shiftConfig p u) (shiftConfig p v) := by
    rintro ⟨z,ok,hit⟩
    refine ⟨shiftConfig p z,fun k ne diff => ok (p+k) (fun e => ne (add_left_cancel e)) diff,(physical_shift p j t z).mp hit⟩
  refine ⟨transport x i w act,fun h => ?_⟩
  have back (u : Config) : shiftConfig (-x) (shiftConfig x u)=u := by funext z;change u (x+(-x+z))=u z;rw [add_neg_cancel_left]
  have z := transport (-x) (x+i) (shiftConfig x w) (shiftConfig x act)
  rw [neg_add_cancel_left,back,back] at z
  exact z h
end KiwiLean.R404.Triangular.GPSLocal

namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSLocal

def originRisk (k t : ℕ) (q : Bias) : ℝ := ((siteLaw half).prod (siteLaw q)).real (angularRisk 0 t (importantSites k))

theorem angular_origin (q : Bias) (i : Site) (t k : ℕ) :
    ((siteLaw half).prod (siteLaw q)).real (angularRisk i t (importantSites k)) = originRisk k t q := by
  let shift := Prod.map (shiftConfig i) (shiftConfig i)
  have pres := (measurePreserving_shiftConfig half i).prod (measurePreserving_shiftConfig q i)
  have pre : angularRisk i t (importantSites k)=shift ⁻¹' angularRisk 0 t (importantSites k) := by
    ext p
    have old := physical_shift i 0 k p.1
    have new := developing_shift i 0 t p.1 p.2
    rw [add_zero] at old new
    exact and_congr (not_congr old) new
  rw [pre,←map_measureReal_apply pres.measurable (meas_angularRisk 0 t (fun j => important_meas j k)),pres.map_eq]
  rfl

theorem price_mono_cut {j k : ℕ} (hj : 1≤j) (jk : j≤k) (t : ℕ) (q : Bias) :
    originRisk j t q≤originRisk k t q :=
  measureReal_mono (fun _ h => ⟨fun arm => h.1 (physical_mono hj jk arm),h.2⟩)

def microRadius (ε R : ℝ) : ℕ := max 1 ⌊ε*R⌋₊

theorem origin_domination {i : Site} {keep : Config→Set Site} {t k : ℕ} (q : Bias)
    (contains : ∀w, physicalArms i k w → i∈keep w) :
    ((siteLaw half).prod (siteLaw q)).real (angularRisk i t keep)≤originRisk k t q :=
  (measureReal_mono (μ:=(siteLaw half).prod (siteLaw q)) (show angularRisk i t keep ⊆ angularRisk i t (importantSites k) from
    fun p h => ⟨fun init => h.1 (contains p.1 init),h.2⟩)).trans_eq (angular_origin q i t k)

#print axioms angular_origin
#print axioms origin_domination
end KiwiLean.R404.Triangular.GPSPlane
