import KiwiLean.R404.TriangularActualGlobalPatchBudget

/-! R404 §8, (16) and (17) for the actual site law conditioned on the
skeleton. Only ordinary local geometric tests, comparison rates, and
the exterior/interior count domination on the skeleton are supplied. -/

noncomputable section

open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular

def reservoirAnchorPatchTestSites (l : ℕ) : Finset Site :=
  (finite_boxAround 0 (2*(l/10))).toFinset

def reservoirRemotePatchTestSites (l : ℕ) (j : Site) : Finset Site :=
  (finite_boxAround 0 (l/1000)).toFinset ∪
    (finite_boxAround (patchCenter (reservoirPatchStep l) j) (2*reservoirPatchStep l)).toFinset

def reservoirLocalMomentConstant (q a K : ℝ) (d : ℕ) : ℝ :=
  (anchoredPatchMomentConstant K + K*(2000:ℝ)^armExponent*(216*volumeArmConstant K)^4)/(a*q^d)

def reservoirMomentBudgetConstant (q a K : ℝ) (d : ℕ) : ℝ :=
  20000001*(1+reservoirLocalMomentConstant q a K d) +
    ((405:ℝ)^2)^5*reservoirLocalMomentConstant q a K d

private theorem fixed_zeroArm_scale {l : ℕ} (hl : 2000 ≤ l) :
    (l:ℝ)/2000 ≤ ((l/1000:ℕ):ℝ) := by
  have H := Nat.mod_add_div l 1000
  have h := Nat.mod_lt l (by norm_num : 0 < (1000:ℕ))
  have J : l ≤ 2000*(l/1000) := by omega
  exact (div_le_iff₀ (by norm_num : 0 < (2000:ℝ))).mpr (by rw [mul_comm]; exact_mod_cast J)

private theorem localBudget_nonneg {q a K : ℝ} (hq : 0 < q) (ha : 0 < a) (hK : 0 ≤ K) (d : ℕ) :
    0 ≤ reservoirLocalMomentConstant q a K d := by
  have V : 0 ≤ volumeArmConstant K := zero_le_one.trans (volumeArmConstant_ge_one K)
  unfold reservoirLocalMomentConstant anchoredPatchMomentConstant
  positivity

theorem reservoirMomentBudgetConstant_pos {q a K : ℝ} (hq : 0 < q) (ha : 0 < a) (hK : 0 ≤ K) (d : ℕ) :
    0 < reservoirMomentBudgetConstant q a K d := by
  have H := localBudget_nonneg hq ha hK d
  unfold reservoirMomentBudgetConstant
  positivity

theorem integrable_cast_pow_of_ae_le {ν : Measure Config} [IsFiniteMeasure ν]
    {W : Config → ℕ} (hW : Measurable W) {N : ℕ} (hB : ∀ᵐ ω ∂ν, W ω ≤ N) (j : ℕ) :
    Integrable (fun ω => (W ω:ℝ)^j) ν := by
  apply (integrable_const ((N:ℝ)^j)).mono'
    (((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hW).pow_const j).aestronglyMeasurable
  filter_upwards [hB] with ω hw
  change ‖(W ω:ℝ)^j‖ ≤ (N:ℝ)^j
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hw) _

namespace PatchSkeleton

variable {ι κ : Type*} (D : PatchSkeleton ι κ)

set_option linter.constructorNameAsVariable false in
/-- Conditional moments of the actual exterior mass and all interior
reservoir counts, after using ordinary arm bounds to pay for dropping
the root join. The only overlap input is a uniform cardinality for the
two specified tests; all radii and sites are the literal grid radii. -/
theorem conditional_reservoir_patch_budget
    (p : Set.Icc (0:ℝ) 1) (F : Finset ι) (G : Finset κ)
    {k l m d : ℕ} (hk : 0 < k) (hl : 2000 ≤ l) (hnum : F.card+G.card ≤ m*k)
    {q a K : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    (ho : ∀ i ∈ F, q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G, q ≤ (siteLaw p).real (D.closed j).event)
    (hRoot : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real D.rootJoin.event)
    (hReach : (D.skeleton F G).event ⊆ fullPlaneArm 0 (l/1000))
    (hArm : ∀ r : ℕ, 0 < r → r ≤ l →
      (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent))
    (hDropA : (F \ D.retainOpen F (reservoirAnchorPatchTestSites l)).card+
      (G \ D.retainClosed G (reservoirAnchorPatchTestSites l)).card ≤ d)
    (hDropR : ∀ j ∈ remoteReservoirPatchIndices k l,
      (F \ D.retainOpen F (reservoirRemotePatchTestSites l j)).card+
        (G \ D.retainClosed G (reservoirRemotePatchTestSites l j)).card ≤ d)
    (W : Config → ℕ) (X : Fin k → Config → ℕ)
    (hWm : Measurable W) (hXm : ∀ i, Measurable (X i))
    (hW : ∀ ω ∈ (D.skeleton F G).event, W ω ≤ (originCluster ω ∩ reservoirShieldRectangle k l).ncard)
    (hX : ∀ (i : Fin k) ω, ω ∈ (D.skeleton F G).event → X i ω ≤
      (originCluster ω ∩ boxAround (positivityReservoirCenter l (i.val+1)) l).ncard) :
    let E := (D.skeleton F G).event
    let ν := (siteLaw p)[|E]
    a*(q^m)^k*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real E ∧
      (∫ ω, (W ω:ℝ)/(l:ℝ)^volumeExponent ∂ν) +
      (∑ i, ∫ ω, ((X i ω:ℝ)/(l:ℝ)^volumeExponent)^4 ∂ν) ≤ reservoirMomentBudgetConstant q a K d*k := by
  let E := (D.skeleton F G).event
  let μ := siteLaw p
  let ν := μ[|E]
  let L := l/1000
  let M := reservoirPatchStep l
  let C := reservoirLocalMomentConstant q a K d
  have hlN : 0 < l := by omega
  have hlR : 0 < (l:ℝ) := Nat.cast_pos.mpr hlN
  have hmE : MeasurableSet E := (D.skeleton F G).reads.measurableSet
  have h16 : a*(q^m)^k*(l:ℝ)^(-armExponent) ≤ μ.real E := by
    calc
      _ = (a*(l:ℝ)^(-armExponent))*(q^m)^k := by ring
      _ ≤ μ.real D.rootJoin.event*(q^m)^k := mul_le_mul_of_nonneg_right hRoot (by positivity)
      _ ≤ _ := D.skeleton_probability_ge_root_mul_pow p F G hq.le hq' hnum ho hc
  have hp : μ E ≠ 0 := by
    intro hz
    have H : 0 < a*(q^m)^k*(l:ℝ)^(-armExponent) := by positivity
    rw [measureReal_def,hz,ENNReal.toReal_zero] at h16
    exact H.not_ge h16
  let _ : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hp
  have ho' (P : Finset Site) (i : ι) (hi : i ∈ F \ D.retainOpen F P) :
      q ≤ μ.real (D.opened i).event := ho i (Finset.mem_sdiff.mp hi).1
  have hc' (P : Finset Site) (j : κ) (hj : j ∈ G \ D.retainClosed G P) :
      q ≤ μ.real (D.closed j).event := hc j (Finset.mem_sdiff.mp hj).1
  have hAnch : (∫ ω, truncatedVolume ((l/10:ℕ):ℝ) ω ^ 4 ∂ν) ≤ C*(l:ℝ)^(4*volumeExponent) := by
    refine (D.originPatch_fourth_conditional p F G (by omega : 0 < l/10) hlN
      (Nat.div_le_self _ _) hq hq' ha hK (reservoirAnchorPatchTestSites l) rfl hDropA
      (ho' _) (hc' _) hRoot hp hArm).trans ?_
    have H : 0 ≤ K*(2000:ℝ)^armExponent*(216*volumeArmConstant K)^4 := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right H) (by positivity)) (by positivity)
  have hL : 0 < L := by dsimp [L]; omega
  have hM : 0 < M := reservoirPatchStep_pos (by omega)
  have hLl : L ≤ l := Nat.div_le_self _ _
  have hMl : M ≤ l := Nat.div_le_self _ _
  have hLM : L ≤ M := by dsimp [L,M,reservoirPatchStep]; omega
  have hSep : ∀ j ∈ remoteReservoirPatchIndices k l, L+2*M < latticeDist 0 (patchCenter M j) :=
    fun j => @remotePatch_separated_zeroArm k l L j hLM
  generalize heR : remoteReservoirPatchIndices k l = RR at hDropR hSep
  have hRem0 : ∀ j ∈ RR,
      (∫ ω, patchOriginCount (patchCenter M j) M ω ^ 4 ∂ν) ≤ C*(l:ℝ)^(4*volumeExponent) := by
    intro j hj
    have H := D.remote_patchOriginCount_fourth_conditional p F G hM hL hlN hMl hLl
      (hSep j hj) hq hq' ha hK (by norm_num : 0 < (2000:ℝ)) (fixed_zeroArm_scale hl)
      (reservoirRemotePatchTestSites l j) rfl (hDropR j hj) (ho' _) (hc' _) hRoot hp hReach hArm
    refine H.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity))
    have hV : 0 ≤ volumeArmConstant K := zero_le_one.trans (volumeArmConstant_ge_one K)
    have hA : 0 ≤ anchoredPatchMomentConstant K := by unfold anchoredPatchMomentConstant; positivity
    exact le_add_of_nonneg_left hA
  have hRem : ∀ j ∈ remoteReservoirPatchIndices k l,
      (∫ ω, patchOriginCount (patchCenter M j) M ω ^ 4 ∂ν) ≤ C*(l:ℝ)^(4*volumeExponent) := by
    rw [heR]
    exact hRem0
  have hWE : ∀ᵐ ω ∂ν, W ω ≤ (originCluster ω ∩ reservoirShieldRectangle k l).ncard :=
    ProbabilityTheory.ae_cond_of_forall_mem hmE hW
  have hXE (i : Fin k) : ∀ᵐ ω ∂ν, X i ω ≤
      (originCluster ω ∩ boxAround (positivityReservoirCenter l (i.val+1)) l).ncard :=
    ProbabilityTheory.ae_cond_of_forall_mem hmE (hX i)
  have hWI : Integrable (fun ω => (W ω:ℝ)) ν := by
    simpa only [pow_one] using integrable_cast_pow_of_ae_le hWm (ν := ν) (N := (reservoirShieldRectangle k l).ncard)
      (by filter_upwards [hWE] with ω hw
          exact hw.trans (Set.ncard_le_ncard inter_subset_right (reservoirShieldRectangle_finite k l))) 1
  have hXI (i : Fin k) : Integrable (fun ω => (X i ω:ℝ)^4) ν :=
    integrable_cast_pow_of_ae_le (hXm i) (ν := ν) (N := (boxAround (positivityReservoirCenter l (i.val+1)) l).ncard)
      (by filter_upwards [hXE i] with ω hx
          exact hx.trans (Set.ncard_le_ncard inter_subset_right (finite_boxAround _ _))) 4
  exact ⟨h16, actual_reservoir_patch_budget ν hk (by omega) W X hWI hXI hWE hXE
    (localBudget_nonneg hq ha hK d) hAnch hRem⟩

end PatchSkeleton

#print axioms PatchSkeleton.conditional_reservoir_patch_budget

end KiwiLean.R404.Triangular

