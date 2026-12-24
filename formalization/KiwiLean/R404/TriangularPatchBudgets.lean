import KiwiLean.R404.TriangularAnchoredPatchTest

/-! R404 §8, (17): actual conditional fourth moments of the two kinds
of patches used in the skeleton construction. The remaining geometric
inputs say exactly which finite tests are dropped and which zero arm
is forced by the open attachment event. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical Topology ProbabilityTheory

namespace KiwiLean.R404.Triangular

def patchOriginCount (z : Site) (M : ℕ) (ω : Config) : ℝ :=
  ∑ x : boxAround 0 M, ({w | z+x.val ∈ originCluster w} : Set Config).indicator (fun _ => (1:ℝ)) ω

theorem patchOriginCount_nonneg (z : Site) (M : ℕ) (ω : Config) :
    0 ≤ patchOriginCount z M ω :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem patchOriginCount_measurable (z : Site) (M : ℕ) : Measurable (patchOriginCount z M) :=
  Finset.measurable_sum _ fun x _ => measurable_const.indicator (measurableSet_mem_originCluster (z+x.val))

theorem patchOriginCount_pow_integrable (p : Set.Icc (0:ℝ) 1) (z : Site) (M k : ℕ) :
    Integrable (fun ω => patchOriginCount z M ω ^ k) (siteLaw p) := by
  apply (integrable_const ((Fintype.card (boxAround 0 M):ℝ)^k)).mono'
    ((patchOriginCount_measurable z M).pow_const k).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (patchOriginCount_nonneg z M ω) _)]
  apply pow_le_pow_left₀ (patchOriginCount_nonneg z M ω)
  calc
    _ ≤ ∑ _x : boxAround 0 M, (1:ℝ) := Finset.sum_le_sum (fun x _ => by
      by_cases h : z+x.val ∈ originCluster ω <;> simp [h])
    _ = _ := by simp

theorem patchOriginCount_le_patchArmCount {z : Site} {M : ℕ} (hFar : 2*M ≤ latticeDist 0 z) (ω : Config) :
    patchOriginCount z M ω ≤ patchArmCount z M ω := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : z+x.val ∈ originCluster ω
  · have hDist : M ≤ latticeDist (z+x.val) 0 := by
      have H := latticeDist_triangle 0 (z+x.val) z
      have J : latticeDist (z+x.val) z ≤ M := by
        have h : latticeDist (z+x.val) z = latticeDist x.val 0 := by
          simpa only [add_zero] using latticeDist_add_left z x.val 0
        rw [h,latticeDist_comm]
        exact x.property
      rw [latticeDist_comm 0 (z+x.val)] at H
      omega
    have H : ω ∈ fullPlaneArm (z+x.val) M :=
      ⟨0,hDist,(mem_originCluster_iff_walk.mp hx).symm⟩
    simp [hx,H]
  · rw [indicator_of_notMem (show ω ∉ {w | z+x.val ∈ originCluster w} from hx)]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

namespace PatchSkeleton

variable {ι κ : Type*} (D : PatchSkeleton ι κ)

/-- A patch away from zero. The guard 2M+L < dist(0,z) makes
all patch bits independent of the necessary zero arm of radius L. -/
theorem remote_patchOriginCount_fourth_conditional (p : Set.Icc (0:ℝ) 1)
    (F : Finset ι) (G : Finset κ) {z : Site} {M L l : ℕ}
    (hM : 0 < M) (hL : 0 < L) (hl : 0 < l) (hMl : M ≤ l) (hLl : L ≤ l)
    (hSep : L+2*M < latticeDist 0 z)
    {q a K θ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hLt : (l:ℝ)/θ ≤ (L:ℝ))
    {d : ℕ} (P : Finset Site)
    (hP : P = (finite_boxAround 0 L).toFinset ∪ (finite_boxAround z (2*M)).toFinset)
    (hcount : (F \ D.retainOpen F P).card+(G \ D.retainClosed G P).card ≤ d)
    (ho : ∀ i ∈ F \ D.retainOpen F P, q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G \ D.retainClosed G P, q ≤ (siteLaw p).real (D.closed j).event)
    (hRoot : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real D.rootJoin.event)
    (hp : siteLaw p (D.skeleton F G).event ≠ 0)
    (hReach : (D.skeleton F G).event ⊆ fullPlaneArm 0 L)
    (hArm : ∀ r : ℕ, 0 < r → r ≤ l →
      (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent)) :
    (∫ ω, patchOriginCount z M ω ^ 4 ∂(siteLaw p)[|(D.skeleton F G).event]) ≤
      ((K*θ^armExponent*(216*volumeArmConstant K)^4)/(a*q^d))*(l:ℝ)^(4*volumeExponent) := by
  subst P
  have hl0 : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hD : Disjoint (finite_boxAround 0 L).toFinset (finite_boxAround z (2*M)).toFinset := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    have H₁ : latticeDist 0 w ≤ L := (finite_boxAround 0 L).mem_toFinset.mp h₁
    have H₂ : latticeDist w z ≤ 2*M := by
      rw [latticeDist_comm]
      exact (finite_boxAround z (2*M)).mem_toFinset.mp h₂
    have := latticeDist_triangle 0 w z
    omega
  have hlPow : 0 < (l:ℝ)^(-armExponent) := Real.rpow_pos_of_pos hl0 _
  have K' : 0 ≤ volumeArmConstant K := zero_le_one.trans (volumeArmConstant_ge_one K)
  have pay : (siteLaw p).real (fullPlaneArm 0 L) ≤ (K*θ^armExponent)*(l:ℝ)^(-armExponent) := by
    rw [origin_fullPlaneArm_eq_radius hL]
    refine (hArm L hL hLl).trans ?_
    have H := Real.rpow_le_rpow_of_nonpos (div_pos hl0 hθ) hLt (by norm_num [armExponent] : -armExponent ≤ 0)
    rw [Real.div_rpow hl0.le hθ.le,Real.rpow_neg hθ.le,div_inv_eq_mul] at H
    exact (mul_le_mul_of_nonneg_left H hK).trans_eq (by ring)
  have mom : (∫ ω, patchArmCount z M ω ^ 4 ∂siteLaw p) ≤
      (216*volumeArmConstant K)^4*(l:ℝ)^(4*volumeExponent) :=
    (patchArmCount_fourth_moment p z hM hK (fun r hr hrM => hArm r hr (hrM.trans ((Nat.div_le_self _ _).trans hMl)))).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMl) (by norm_num [volumeExponent])) (by positivity))
  have Zi : Integrable (fun ω => patchArmCount z M ω ^ 4) (siteLaw p) := by
    apply (integrable_const ((Fintype.card (boxAround 0 M):ℝ)^4)).mono'
      ((patchArmCount_measurable z M).pow_const 4).aestronglyMeasurable
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (patchArmCount_nonneg z M ω) _)]
    apply pow_le_pow_left₀ (patchArmCount_nonneg z M ω)
    calc
      _ ≤ ∑ _x : boxAround 0 M, (1:ℝ) := Finset.sum_le_sum (fun x _ => by
        by_cases h : ω ∈ fullPlaneArm (z+x.val) M <;> simp [h])
      _ = _ := by simp
  have H := D.conditional_patch_bound_of_independent_arm p F G hD (fullPlaneArm_reads 0 L)
    hq hq' ha hlPow (show 0 ≤ (216*volumeArmConstant K)^4*(l:ℝ)^(4*volumeExponent) by positivity)
    (show 0 ≤ K*θ^armExponent by positivity) hcount ho hc hRoot pay hp
    (patchOriginCount_pow_integrable p z M 4) Zi
    (by intro x y h; exact congrArg (fun t : ℝ => t^4) (patchArmCount_reads z M h))
    (fun w => pow_nonneg (patchArmCount_nonneg z M w) _)
    (fun w hw => ⟨hReach hw, pow_le_pow_left₀ (patchOriginCount_nonneg z M w)
      (patchOriginCount_le_patchArmCount (by omega) w) _⟩) mom
  exact H.trans_eq (by ring)

/-- The origin patch uses only a local anchored tuple test, so its
unconditional moment itself carries the arm factor. -/
theorem originPatch_fourth_conditional (p : Set.Icc (0:ℝ) 1)
    (F : Finset ι) (G : Finset κ) {M l : ℕ} (hM : 0 < M) (hl : 0 < l) (hMl : M ≤ l)
    {q a K : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hK : 0 ≤ K)
    {d : ℕ} (P : Finset Site) (hP : P = (finite_boxAround 0 (2*M)).toFinset)
    (hcount : (F \ D.retainOpen F P).card+(G \ D.retainClosed G P).card ≤ d)
    (ho : ∀ i ∈ F \ D.retainOpen F P, q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G \ D.retainClosed G P, q ≤ (siteLaw p).real (D.closed j).event)
    (hRoot : a*(l:ℝ)^(-armExponent) ≤ (siteLaw p).real D.rootJoin.event)
    (hp : siteLaw p (D.skeleton F G).event ≠ 0)
    (hArm : ∀ r : ℕ, 0 < r → r ≤ l →
      (siteLaw p).real {ω | (r:ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(r:ℝ)^(-armExponent)) :
    (∫ ω, truncatedVolume (M:ℝ) ω ^ 4 ∂(siteLaw p)[|(D.skeleton F G).event]) ≤
      (anchoredPatchMomentConstant K/(a*q^d))*(l:ℝ)^(4*volumeExponent) := by
  subst P
  have hl0 : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hlPow : 0 < (l:ℝ)^(-armExponent) := Real.rpow_pos_of_pos hl0 _
  have K' : 0 ≤ volumeArmConstant K := zero_le_one.trans (volumeArmConstant_ge_one K)
  have hC : 0 ≤ anchoredPatchMomentConstant K := by unfold anchoredPatchMomentConstant; positivity
  have mom : (∫ ω, anchoredPatchTest M ω ∂siteLaw p) ≤
      (anchoredPatchMomentConstant K*(l:ℝ)^(4*volumeExponent))*(l:ℝ)^(-armExponent) := by
    refine (integral_anchoredPatchTest_le p hM hK (fun r hr hrM =>
      hArm r hr (hrM.trans ((Nat.div_le_self _ _).trans hMl)))).trans ?_
    rw [mul_assoc,← Real.rpow_add hl0,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMl) (by norm_num [volumeExponent,armExponent])) hC
  have H := D.conditional_patch_bound_of_local_test p F G _ hq hq' ha hlPow
    (mul_nonneg hC (Real.rpow_nonneg hl0.le _)) hcount ho hc hRoot hp
    (integrable_truncatedVolume_pow (M:ℝ) 4 (siteLaw p)) (anchoredPatchTest_integrable p M)
    (anchoredPatchTest_reads M) (anchoredPatchTest_nonneg M)
    (fun w _ => truncatedVolume_fourth_le_anchoredPatchTest M w) mom
  exact H.trans_eq (by ring)

end PatchSkeleton

#print axioms PatchSkeleton.remote_patchOriginCount_fourth_conditional
#print axioms PatchSkeleton.originPatch_fourth_conditional

end KiwiLean.R404.Triangular

