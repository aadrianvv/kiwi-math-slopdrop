import KiwiLean.R404.Dec23CriticalPaperLimits
import KiwiLean.R404.Dec23ClockDiskCore
import KiwiLean.R404.TriangularPivotalScales

/-! Four-arm incursions at a deterministic intermediate cut have
summably small cost along that cut. The proof uses the genuine critical
four-arm ratio with an exponent strictly above one and the independence
of each cut ball from the origin. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Pivotal
open scoped Topology Classical

theorem critical_four_on_cut {D : ℝ → Set Site} {B : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 2 z s t ≤ K * ((s:ℝ)/t)^(9/8:ℝ) := by
  obtain ⟨S,raw⟩ := papers.ratio 4 (Or.inl rfl)
  let e : ℝ := 9/8
  have ep : 0 ≤ e := by norm_num [e]
  obtain ⟨d,dp,H⟩ := uniform_power_of_sequential_log (PhysicalArm.weight D critical 4)
    (by norm_num [e,polyExponent] : e < polyExponent 4) raw
  let c := max 1 (d^e)⁻¹
  have c1 : 1 ≤ c := le_max_left _ _
  apply late_disk_to_all_annuli disks 2 (by decide) critical (S:=max 1 S) (C:=c) ep
  intro u v su uv
  have up : 0 < u := zero_lt_one.trans_le ((le_max_left _ _).trans su)
  have vp := up.trans uv
  by_cases sm : u/v ≤ d
  · exact (H u v su uv sm).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (div_nonneg up.le vp.le) _) c1)
  · apply (show PhysicalArm.weight D critical 4 u v ≤ 1 from measureReal_le_one).trans
    have dd := Real.rpow_pos_of_pos dp e
    exact (inv_mul_cancel₀ dd.ne').symm.le.trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow dp.le (le_of_not_ge sm) ep) dd.le (zero_le_one.trans c1))

def clear (r s : ℕ) (L : Finset Site) : Set Config :=
  Clock.alternating (Clock.diskExit (40*(r:ℝ))) \ (⋃ z ∈ L, phaseEvent 2 z s r)

private theorem inner_reads (r : ℕ) (rp : 4 ≤ r) :
    ReadsSites (boxAround 0 (3*r)) (Clock.alternating (Clock.diskExit r)) := by
  intro ω ν h
  apply Clock.reads_alternating (Nat.cast_nonneg r) (fun _ hz => hz)
  intro z hz
  apply h
  change latticeDist 0 z ≤ 3*r
  rw [latticeDist, sub_zero]
  have u : (4:ℝ) ≤ r := by exact_mod_cast rp
  have v : euclideanRadius z < (r:ℝ)+2 := hz.1
  exact_mod_cast (show (siteRadius z:ℝ) ≤ 3*(r:ℝ) by
    linarith only [u,v,latticeRadius_le_twice_euclidean z])

theorem clear_bound (p : Icc (0:ℝ) 1) (r s : ℕ) (rp : 4 ≤ r) (L : Finset Site)
    (far : ∀ z ∈ L, 6*r ≤ latticeDist 0 z) :
    (siteLaw p).real (Clock.alternating (Clock.diskExit (40*(r:ℝ)))) ≤ (siteLaw p).real (clear r s L)
      + (siteLaw p).real (Clock.alternating (Clock.diskExit r)) * ∑ z ∈ L, phaseCost p 2 z s r := by
  let U := Clock.alternating (Clock.diskExit r)
  let E := fun z => U ∩ phaseEvent 2 z s r
  have inc : Clock.alternating (Clock.diskExit (40*(r:ℝ))) ⊆
      clear r s L ∪ ⋃ z ∈ L, E z := by
    intro ω arms
    by_cases h : ω ∈ ⋃ z ∈ L, phaseEvent 2 z s r
    · obtain ⟨z,hz,hit⟩ := mem_iUnion₂.mp h
      exact Or.inr (mem_iUnion₂.mpr ⟨z,hz,Clock.alternating_mono
        (fun x (hx : 40*(r:ℝ) ≤ euclideanRadius x) => show (r:ℝ) ≤ euclideanRadius x by
          linarith [Nat.cast_nonneg (α:=ℝ) r]) arms,hit⟩)
    exact Or.inl ⟨arms,h⟩
  apply (measureReal_mono inc (measure_ne_top (siteLaw p) _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le L E).trans_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  exact measureReal_inter_of_reads p (finite_boxAround 0 (3*r))
    ((finite_boxAround z r).subset inter_subset_left)
    ((box_disjoint' (by have := far z hz; omega : 3*r+r < latticeDist 0 z)).mono_right
      inter_subset_left) (inner_reads r rp) (shell_reads 2 z s r)

/-- Uniform for all cuts with linearly many centres, even when both
the location and the width of the cut depend on the target radius. -/
theorem critical_clear {D : ℝ → Set Site} {B d : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (A : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → s*n ≤ r →
      ∀ L : Finset Site, L.card ≤ A*n → (∀ z ∈ L, 6*r ≤ latticeDist 0 z) →
        a ≤ (siteLaw critical).real (clear r s L) * (r:ℝ)^(5/4:ℝ) := by
  obtain ⟨K,K1,power⟩ := critical_four_on_cut disks papers
  let a := (d / (40:ℝ)^(5/4:ℝ))/4
  have ap : 0 < a := by unfold a; positivity
  have small : Tendsto (fun n : ℕ => 2*d*((A:ℝ)*K) * (n:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using! (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8)).comp
      tendsto_natCast_atTop_atTop).const_mul (2*d*((A:ℝ)*K)))
  obtain ⟨n,scale,np⟩ := ((small.eventually (eventually_lt_nhds ap)).and
    (eventually_gt_atTop 0)).exists
  have np' : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have low := ((sharp.dilate (by norm_num : (0:ℝ)<40)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_nhds (show 2*a < d / (40:ℝ)^(5/4:ℝ) by unfold a at *; linarith))
  have hi := (sharp.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_lt_nhds (show d < 2*d by linarith))
  refine ⟨n,np,a,ap,?_⟩
  filter_upwards [low,hi,eventually_ge_atTop 4] with r lower upper big s sp sn L size far
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have Kp : 0 < K := zero_lt_one.trans_le K1
  have ratio : (s:ℝ)/r ≤ 1/(n:ℝ) := (div_le_div_iff₀ rp np').mpr (by
    rw [one_mul]; exact_mod_cast sn)
  have pay : (∑ z ∈ L, phaseCost critical 2 z s r) ≤ (A:ℝ)*K * (n:ℝ)^(-(1/8:ℝ)) := by
    have st := (Nat.le_mul_of_pos_right s np).trans sn
    calc
      _ ≤ ∑ _z ∈ L, K * (1/(n:ℝ))^(9/8:ℝ) := Finset.sum_le_sum fun z _ =>
        (power z s r sp st).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) ratio (by norm_num)) Kp.le)
      _ = (L.card:ℝ) * (K * (1/(n:ℝ))^(9/8:ℝ)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (A:ℝ)*(n:ℝ) * (K * (1/(n:ℝ))^(9/8:ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
      _ = _ := by
        rw [one_div,Real.inv_rpow np'.le,← Real.rpow_neg np'.le]
        rw [show -(1/8:ℝ) = 1 + -(9/8:ℝ) by norm_num,Real.rpow_add np',Real.rpow_one]
        ring
  change 2*a < Clock.weight (Clock.diskExit (40*(r:ℝ))) * (r:ℝ)^(5/4:ℝ) at lower
  change Clock.weight (Clock.diskExit r) * (r:ℝ)^(5/4:ℝ) < 2*d at upper
  have sum0 : 0 ≤ ∑ z ∈ L, phaseCost critical 2 z s r :=
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have combined := mul_le_mul upper.le pay sum0 (by positivity)
  rw [← mul_assoc] at combined
  have cut := mul_le_mul_of_nonneg_right (clear_bound critical r s big L far)
    (Real.rpow_nonneg rp.le (5/4:ℝ))
  unfold Clock.weight at lower combined
  linarith only [combined,lower,scale,cut]

#print axioms critical_four_on_cut
#print axioms critical_clear
end KiwiLean.R404.Triangular.Nolin.Gates
