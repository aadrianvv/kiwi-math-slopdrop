import KiwiLean.R404.Dec24GPSWiredBoxShields
import KiwiLean.R404.Dec24GPSRelativeOccupation

/-! All two-block comparisons in the area proof live on one actual
iid sample. Translation changes the observation frame, not the law or
the domain that the particles must be connected to. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal

def translatedRegion (q : Site) (U : Set Site) := (fun z : Site=>q+z) ⁻¹' U
def spatialTarget (q : Site) (T : Set Site) := (fun z : Site=>q+z) '' T

theorem restore_spatial_target (q : Site) (T : Set Site) :
    spatialTarget q (translatedRegion q T)=T := by
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩;exact h
  · intro h
    refine ⟨x-q,?_,by change q+(x-q)=x;abel⟩
    change q+(x-q)∈T
    rwa [show q+(x-q)=x by abel]

theorem translating_wired_reach (q z : Site) (U : Set Site) (w : Config) :
    q+z∈wired U w ↔ z∈wired (translatedRegion q U) (shiftConfig q w) := by
  have E : (fun s : Site=>(q+z)+s) ⁻¹' U=(fun s : Site=>z+s) ⁻¹' translatedRegion q U := by
    ext x;change (q+z)+x∈U ↔ q+(z+x)∈U;rw [add_assoc]
  have F : shiftConfig (q+z) w=shiftConfig z (shiftConfig q w) := by
    funext x;change w ((q+z)+x)=w (q+(z+x));rw [add_assoc]
  exact (wired_recenter_sample U (q+z) w).trans (by rw [E,F];exact (wired_recenter_sample _ _ _).symm)

theorem spatial_wired_box (q : Site) (U T : Set Site) :
    wiredMeets U (spatialTarget q T)=shiftConfig q ⁻¹' wiredMeets (translatedRegion q U) T := by
  ext w
  constructor
  · rintro ⟨z,⟨t,ht,rfl⟩,wire⟩;exact ⟨t,ht,(translating_wired_reach q t U w).mp wire⟩
  · rintro ⟨t,ht,wire⟩;exact ⟨q+t,⟨t,ht,rfl⟩,(translating_wired_reach q t U w).mpr wire⟩

theorem all_sites_at_singleton (U : Set Site) (z : Site) :
    occupiedSites U {z}=wiredMeets U {z} := by ext w; simp [occupiedSites,wiredMeets]

theorem spatial_wired_occupied (q z : Site) (U : Set Site) :
    occupiedSites U {q+z}=shiftConfig q ⁻¹' occupiedSites (translatedRegion q U) {z} := by
  ext w
  simpa only [occupiedSites,mem_ofPred_eq,mem_preimage,mem_singleton_iff,forall_eq] using translating_wired_reach q z U w

theorem spatial_wired_coarse (q : Site) (r : ℝ) (U : Set Site) :
    wiredMeets U (spatialTarget q (disk r))=shiftConfig q ⁻¹' reach (translatedRegion q U) r := by
  rw [spatial_wired_box]
  congr 1
  ext w
  change (∃x,euclideanRadius x≤r ∧ x∈wired (translatedRegion q U) w) ↔
    ∃x,x∈wired (translatedRegion q U) w ∧ euclideanRadius x≤r
  simp only [and_comm]

theorem original_joint_wired (μ : Measure Config) (q : Site)
    (mp : MeasurePreserving (shiftConfig q) μ μ) {E F : Set Config} (me : MeasurableSet E) (mf : MeasurableSet F) :
    μ.real ((shiftConfig q ⁻¹' E)∩(shiftConfig q ⁻¹' F))=μ.real (E∩F) :=
  mp.measureReal_preimage (me.inter mf).nullMeasurableSet

#print axioms spatial_wired_occupied
#print axioms spatial_wired_coarse
end KiwiLean.R404.GPSOccupation
end
