import KiwiLean.R404.TriangularShell

/-! # Exact dyadic decomposition of the literal whole-plane cluster atoms -/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators
namespace KiwiLean.R404.Triangular

/-- An atom at finite cluster size n automatically excludes an infinite cluster. -/
def fullVolumeMass (p : Set.Icc (0 : ℝ) 1) (n : ℕ) : ℝ :=
  (siteLaw p).real {ω | clusterVolume ω = (n:ℕ∞)}

theorem lastShellMass_one_eq_full (p : Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    lastShellMass p 1 n = fullVolumeMass p n := by
  unfold lastShellMass terminalShellMass measuredShellMass fullVolumeMass
  congr 1
  ext ω
  constructor
  · intro h
    exact h.2
  · intro h
    refine ⟨⟨?_,(finite_radius_iff_finite_volume ω).mpr (h.symm ▸ ENat.natCast_ne_top n)⟩,h⟩
    rw [ENNReal.ofReal_one]
    by_contra! hlt
    have hv := volume_le_one_of_radius_lt_one hlt
    rw [h] at hv
    have h' : n ≤ 1 := by exact_mod_cast hv
    omega

theorem lastShellMass_split (p : Set.Icc (0 : ℝ) 1) (r : ℝ) (n : ℕ) :
    lastShellMass p r n = shellMass p r n + lastShellMass p (2*r) n := by
  let S := shellFiber (radialShell clusterRadius r) clusterVolume n
  let T := shellFiber (terminalShell clusterRadius (2*r)) clusterVolume n
  have hU : shellFiber (terminalShell clusterRadius r) clusterVolume n = S ∪ T := by
    ext ω
    constructor
    · rintro ⟨⟨hr,hfin⟩,hv⟩
      by_cases h : clusterRadius ω < ENNReal.ofReal (2*r)
      · exact Or.inl ⟨⟨hr,h⟩,hv⟩
      · exact Or.inr ⟨⟨le_of_not_gt h,hfin⟩,hv⟩
    · rintro (⟨⟨hr,h⟩,hv⟩ | ⟨⟨hr,hfin⟩,hv⟩)
      · exact ⟨⟨hr,ne_top_of_lt (h.trans_le le_top)⟩,hv⟩
      · refine ⟨⟨?_,hfin⟩,hv⟩
        by_cases hr0 : 0 ≤ r
        · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hr
        · simpa only [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hr0)] using
            (zero_le : 0 ≤ clusterRadius ω)
  have hd : Disjoint S T := Set.disjoint_left.mpr fun _ hS hT =>
    (not_lt_of_ge hT.1.1) hS.1.2
  have hm : MeasurableSet T :=
    shellFiber_measurable (terminalShell_measurable measurable_clusterRadius _) measurable_clusterVolume _
  change (siteLaw p).real (shellFiber (terminalShell clusterRadius r) clusterVolume n) =
    (siteLaw p).real S + (siteLaw p).real T
  rw [hU, measureReal_union hd hm]

theorem fullVolumeMass_eq_dyadic (p : Set.Icc (0 : ℝ) 1) (N : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    fullVolumeMass p n =
      (∑ k ∈ Finset.range N, shellMass p ((2:ℝ)^k) n) +
        lastShellMass p ((2:ℝ)^N) n := by
  induction N with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero] using
      (lastShellMass_one_eq_full p hn).symm
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc,
      pow_succ, mul_comm ((2:ℝ)^N) 2, ← lastShellMass_split]

theorem diff_fullVolumeMass_eq_dyadic (p : Set.Icc (0 : ℝ) 1) (N j : ℕ)
    {n : ℕ} (hn : 2 ≤ n) :
    diff j (fullVolumeMass p) n =
      (∑ k ∈ Finset.range N, diff j (shellMass p ((2:ℝ)^k)) n) +
        diff j (lastShellMass p ((2:ℝ)^N)) n := by
  induction j generalizing n with
  | zero => exact fullVolumeMass_eq_dyadic p N hn
  | succ j ih =>
    simp only [diff]
    rw [ih (show 2 ≤ n+1 by omega), ih hn, Finset.sum_sub_distrib]
    ring

#print axioms volume_le_one_of_radius_lt_one
#print axioms fullVolumeMass_eq_dyadic
#print axioms diff_fullVolumeMass_eq_dyadic

end KiwiLean.R404.Triangular
