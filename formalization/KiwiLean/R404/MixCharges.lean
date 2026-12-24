import KiwiLean.R404.MixBridge

/-! # A comparison uniform both in the outer endpoint and the size of the free hole -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

theorem mass_nn (V : Set Config) : 0 ≤ mass V := measureReal_nonneg
theorem ch_nn (r t : ℕ) : 0 ≤ charge r t := mass_nn _
theorem j_nn (r t : ℕ) (E : Set Config) : 0 ≤ joint r t E := mass_nn _
theorem j_le (r t : ℕ) (E : Set Config) : joint r t E ≤ charge r t :=
  measureReal_mono inter_subset_left

theorem crop (sr : s ≤ r) (bp : 1 ≤ b) (bt : b ≤ t) :
    frozen 0 s t ⊆ frozen 0 r b := fun _ h => wildcard_crop sr bp bt h

theorem joint_left (sr : s ≤ r) (rp : 1 ≤ r) (rt : r ≤ t) (read : ReadsColors (boxAround 0 r) E) :
    joint s t E ≤ joint s r E * charge r t := by
  have top : frozen 0 s t ∩ E ⊆ (frozen 0 s r ∩ E) ∩ frozen 0 r t :=
    fun _ h => ⟨⟨crop le_rfl rp rt h.1,h.2⟩,crop sr (by omega) le_rfl h.1⟩
  apply (measureReal_mono top).trans
  exact le_of_eq (independent (finite_boxAround 0 r) (finite_band 0 r t)
    (disjoint_left.mpr fun _ a b => b.2 a)
    (fun {_ _} h => and_congr (read_band _ _ (h.mono sdiff_subset)) (read h)) (read_band ..))

theorem joint_right (sr : s ≤ r) (rp : 1 ≤ r) (rt : r ≤ t) (fin : S.Finite)
    (read : ReadsColors S E) (out : ∀ x ∈ S, r < latticeDist 0 x) :
    joint s t E ≤ charge s r * joint r t E := by
  have top : frozen 0 s t ∩ E ⊆ frozen 0 s r ∩ (frozen 0 r t ∩ E) :=
    fun _ h => ⟨crop le_rfl rp rt h.1,crop sr (by omega) le_rfl h.1,h.2⟩
  apply (measureReal_mono top).trans
  refine le_of_eq (independent (finite_band 0 s r) ((finite_band 0 r t).union fin)
    (disjoint_left.mpr ?_) (read_band ..) (fun {_ _} h =>
      and_congr (read_band _ _ (h.mono subset_union_left)) (read (h.mono subset_union_right))))
  rintro x a (b|c)
  · exact b.2 a.1
  exact (out x c).not_ge a.1

theorem split_charge (sr : s ≤ r) (rp : 1 ≤ r) (rt : r ≤ t) :
    charge s t ≤ charge s r * charge r t := by
  have h := joint_left sr rp rt (E:=univ) (fun {_ _} _ => iff_of_true trivial trivial)
  simpa only [joint,charge,inter_univ] using h

theorem root_lower {d : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, c ≤ charge 0 t * (t:ℝ)^(5/4:ℝ) := by
  have pos : 0 < d/(3:ℝ)^(5/4:ℝ) := by positivity
  obtain ⟨c,cp,lo⟩ := exists_between pos
  refine ⟨c,cp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((order.dilate (by norm_num : (0:ℝ) < 3)).lower c lo),
    eventually_ge_atTop (1:ℕ)] with t h tp
  apply h.le.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have incl : alternating (diskExit (3*t)) ⊆ frozen 0 0 t := by
    intro w hit
    exact (frozen_center ..).mpr (disk_root tp (by have p : 0 < (t:ℝ) := (by positivity);linarith) hit)
  exact measureReal_mono (μ:=siteLaw half) incl

#print axioms joint_right
#print axioms root_lower
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
