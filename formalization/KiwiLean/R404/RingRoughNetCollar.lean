import KiwiLean.R404.RingRoughGateSnapshot
import KiwiLean.R404.RingWiredNetwork

/-! A slight enlargement of each finite cover avoids every tangency
at the origin. After fixing the cover, arbitrarily small squares lie
on one side of every disk boundary simultaneously at every mesh. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology Classical

theorem collar_exists (n : ℕ) :
    ∃ r ∈ Ioo (panelStep n) (2*panelStep n), ∀ z ∈ panelNet n, ‖z‖ ≠ r := by
  have fin : (panelNet n).Finite := (panel_net_exists n).choose_spec.2.1
  obtain ⟨r,h,low⟩ := ((fin.image (fun z => ‖z‖)).countable.dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (show panelStep n < 2*panelStep n by linarith [panel_step_pos n]))
  exact ⟨r,low,fun z hz eq => h ⟨z,hz,eq⟩⟩

def netWidth (n : ℕ) := (collar_exists n).choose

def cleanSquare (n i : ℕ) : Prop :=
  ∀ z ∈ panelNet n, 2 * panelStep i < |‖z‖ - netWidth n|

theorem clean_square_eventually (n : ℕ) : ∀ᶠ i in atTop, cleanSquare n i := by
  have fin : (panelNet n).Finite := (panel_net_exists n).choose_spec.2.1
  apply (eventually_all_finite fin).mpr
  intro z hz
  have gap := abs_pos.mpr (sub_ne_zero.mpr ((collar_exists n).choose_spec.2 z hz))
  have small := panel_step_small.eventually
    ((eventually_lt_nhds (half_pos gap)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [small] with i hi
  exact (by linarith only [hi] : 2*panelStep i < |‖z‖ - (collar_exists n).choose|)

theorem clean_square_membership {n i : ℕ} (clear : cleanSquare n i)
    {T : Fin 3 → Set ℂ} (sub : ∀ j, T j ⊆ panelNet n)
    {N : ℝ} (np : 0 < N) (j : Fin 3) {x : Site} (hx : x ∈ boxAround 0 ⌊panelStep i * N⌋₊) :
    x ∈ physicalPanel (netWidth n) N T j ↔ ∃ z ∈ T j, ‖z‖ < netWidth n := by
  have near : ‖center x / (N:ℂ)‖ ≤ 2*panelStep i := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np,center_norm,div_le_iff₀ np,mul_assoc]
    have low : (latticeDist 0 x:ℝ) ≤ panelStep i*N :=
      (Nat.cast_le.mpr hx).trans (Nat.floor_le (mul_nonneg (panel_step_pos i).le np.le))
    exact (euclideanRadius_le_two_latticeDist_zero _).trans (by gcongr)
  constructor
  · rintro ⟨z,hz,hit⟩
    refine ⟨z,hz,?_⟩
    have low := dist_triangle z (center x/(N:ℂ)) 0
    rw [dist_zero_right,dist_zero_right,dist_comm z] at low
    rcases lt_abs.mp (clear z (sub _ hz)) with l | l <;> linarith only [l,near,low,hit]
  rintro ⟨z,hz,hit⟩
  refine ⟨z,hz,?_⟩
  have low := dist_triangle (center x/(N:ℂ)) 0 z
  rw [dist_zero_right,dist_zero_left] at low
  rcases lt_abs.mp (clear z (sub _ hz)) with l | l <;> linarith only [l,near,low,hit]

#print axioms clean_square_eventually
#print axioms clean_square_membership
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
