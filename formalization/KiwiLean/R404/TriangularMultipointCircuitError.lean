import KiwiLean.R404.TriangularEuclideanArmConditioning
import KiwiLean.R404.TriangularAnnularTrialsHarris

/-! R404 PROOF §3: quantitative replacement of the actual
multipoint cutoff H by its actual disk proxy H_δ under simultaneous
microscopic conditioning. The error is a finite sum of independent
annular failures; Harris is derived for this actual Bernoulli law.
No coupling of different source laws or scaling limit is asserted. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory BigOperators symmDiff

namespace KiwiLean.R404.Triangular

def jointLocatedPointArms {ι : Type*} (R : ℝ) (x : ι → Site) (z : ι → PhysicalPlane) (b : ℝ) :
    Set Config := ⋂ i, locatedPointArm R (x i) (z i) b

def euclideanJointCutoff {ι : Type*} (R K : ℝ) (x : ι → Site) : Set Config :=
  jointOrigin x ∩ {ω | EuclideanArm (K*R) ω}ᶜ

def euclideanProxyEvent {ι : Type*} (R δ K : ℝ) (z : ι → PhysicalPlane) (o : ι) : Set Config :=
  {ω | DiskCutoffProxy ω (fun i => locatedDisk R (z i) δ) o (locatedExterior R 0 K)}

theorem measurableSet_jointLocatedPointArms {ι : Type*} [Countable ι]
    (R : ℝ) (x : ι → Site) (z : ι → PhysicalPlane) (b : ℝ) :
    MeasurableSet (jointLocatedPointArms R x z b) :=
  MeasurableSet.iInter (fun _ => measurableSet_openBetween _ _)

theorem euclideanJointCutoff_subset_jointLocatedPointArms {ι : Type*} {R K b : ℝ}
    {x : ι → Site} {z : ι → PhysicalPlane}
    (hFar : ∀ i, ∃ j, x j ∈ locatedExterior R (z i) b) :
    euclideanJointCutoff R K x ⊆ jointLocatedPointArms R x z b := by
  intro ω hω
  refine mem_iInter.mpr fun i => ?_
  obtain ⟨j,hj⟩ := hFar i
  exact ⟨x i,Set.mem_singleton _,x j,hj,
    (mem_originCluster_iff_walk.mp (hω.1 i)).symm.trans (mem_originCluster_iff_walk.mp (hω.1 j))⟩

private theorem multipoint_of_trials {ι : Type*} {R δ b b' K : ℝ} (hR : 0 < R)
    (x : ι → Site) (z : ι → PhysicalPlane) (o : ι) (h0 : x o = 0) (hz0 : z o = 0)
    {t n : ℕ} (ht : 20 ≤ t) (hSmall : b' < b) (hCut : b' < K)
    (hCenters : ∀ i, x i ∈ locatedDisk R (z i) δ)
    (hFits : ∀ i, locatedDisk R (z i) δ ⊆ boxAround (x i) (t/4))
    (hBound : ∀ i, boxAround (x i) (annularTrialScale t n) ⊆ locatedDisk R (z i) b')
    (hDis : Pairwise fun i j => Disjoint (boxAround (x i) (annularTrialScale t n))
      (boxAround (x j) (annularTrialScale t n)))
    {ω : Config} (hArm : ω ∈ jointLocatedPointArms R x z b)
    (hGood : ∀ i, ω ∈ anyAnnularTrial (x i) t n) :
    (ω ∈ euclideanJointCutoff R K x) ↔ (ω ∈ euclideanProxyEvent R δ K z o) := by
  have hex (i : ι) : ∃ k : Fin n, ∃ C : AnnularCandidate (x i) (annularTrialScale t k.val),
      C.boundary ⊆ openSites ω := mem_iUnion.mp (hGood i)
  choose k C hC using hex
  have hk (i : ι) : annularTrialScale t (k i).val ≤ annularTrialScale t n :=
    annularTrialScale_mono t (k i).isLt.le
  let G : MultipointCircuits ι :=
    { center := x
      contour := fun i => (C i).val
      zone := fun i => boxAround (x i) (annularTrialScale t n)
      zone_disjoint := hDis
      inside_subset := fun i _ hh => (show latticeDist (x i) _ ≤ annularTrialScale t (k i).val from
        (C i).inside_subset_box hh).trans (hk i)
      rim_subset := fun i _ hh => (show latticeDist (x i) _ ≤ annularTrialScale t (k i).val from
        (C i).boundary_subset_box hh).trans (hk i) }
  have hInside (i : ι) : locatedDisk R (z i) δ ⊆ G.inside i := by
    have htk : t ≤ annularTrialScale t (k i).val := by
      simpa only [annularTrialScale,pow_zero,mul_one] using annularTrialScale_mono t (Nat.zero_le (k i).val)
    refine (hFits i).trans ?_
    intro y hy
    refine (C i).inner_box_inside (ht.trans htk) ?_
    exact (show latticeDist (x i) y ≤ t/4 from hy).trans (Nat.div_le_div_right htk)
  exact G.jointOrigin_cutoff_iff_euclideanDiskProxy hC hR z o h0 hz0 hCenters hInside hBound
    hSmall hCut (fun i => mem_iInter.mp hArm i)

/-- Literal Eq. (6) pre-comparison, with n geometric RSW trials per
marked disk. The right side is relative to the simultaneous arm
probability, not the unconditioned probability of annular failures. -/
theorem measureReal_jointCutoff_compare_proxy_on_arms {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R δ b b' K : ℝ} (hR : 0 < R)
    (x : ι → Site) (z : ι → PhysicalPlane) (o : ι) (h0 : x o = 0) (hz0 : z o = 0)
    {t n : ℕ} (ht : 20 ≤ t) (hSmall : b' < b) (hCut : b' < K) (hδ : δ < b)
    (hCenters : ∀ i, x i ∈ locatedDisk R (z i) δ)
    (hFits : ∀ i, locatedDisk R (z i) δ ⊆ boxAround (x i) (t/4))
    (hBound : ∀ i, boxAround (x i) (annularTrialScale t n) ⊆ locatedDisk R (z i) b')
    (hDis : Pairwise fun i j => Disjoint (boxAround (x i) (annularTrialScale t n))
      (boxAround (x j) (annularTrialScale t n)))
    {q : ℝ} (hq : q ≤ 1) (hRSW : ∀ (i : ι) (k : Fin n), q ≤
      (siteLaw p).real (openSurroundingCircuit (x i) (annularTrialScale t k.val))) :
    |(siteLaw p).real (euclideanJointCutoff R K x ∩ jointLocatedPointArms R x z b) -
      (siteLaw p).real (euclideanProxyEvent R δ K z o ∩ jointLocatedPointArms R x z b)| ≤
        (siteLaw p).real (jointLocatedPointArms R x z b) * (Fintype.card ι * (1-q)^n) := by
  let μ := siteLaw p
  let A := jointLocatedPointArms R x z b
  let H := euclideanJointCutoff R K x
  let P := euclideanProxyEvent R δ K z o
  let S := ⋃ i, locatedDisk R (z i) (b+R⁻¹)
  have hS : S.Finite := Set.finite_iUnion (fun i => finite_locatedDisk hR (z i) _)
  have hArmLoc (i : ι) :
      ReadsColors (locatedDisk R (z i) (b+R⁻¹)) (locatedPointArm R (x i) (z i) b) :=
    readsColors_locatedPointArm hR ((show dist (scaledEquilateral R (x i)) (z i) ≤ δ from hCenters i).trans_lt hδ)
  have hA : ReadsColors S A := ReadsColors.iInter_same_support
    (fun i => (hArmLoc i).mono (fun _ ht => mem_iUnion.mpr ⟨i,ht⟩))
  have hiA : IncreasingColors A := by
    intro ω ω' hw he
    exact mem_iInter.mpr fun i => locatedPointArm_increasing R (x i) (z i) b (mem_iInter.mp hw i) he
  have hH : MeasurableSet H := (measurableSet_jointOrigin x).inter (measurableSet_euclideanArm _).compl
  have hP : MeasurableSet P := measurableSet_diskCutoffProxy _ _ _
  have hAm := hA.measurableSet hS
  have hSub : (H ∩ A) ∆ (P ∩ A) ⊆ ⋃ i, A ∩ (anyAnnularTrial (x i) t n)ᶜ := by
    intro ω hw
    have hh := Set.mem_symmDiff.mp hw
    have hwA : ω ∈ A := hh.elim (fun hh => hh.1.2) (fun hh => hh.1.2)
    by_contra hb
    have hGood (i : ι) : ω ∈ anyAnnularTrial (x i) t n := by
      by_contra hbad
      exact hb (mem_iUnion.mpr ⟨i,hwA,hbad⟩)
    have hEq : ω ∈ H ↔ ω ∈ P :=
      multipoint_of_trials hR x z o h0 hz0 ht hSmall hCut hCenters hFits hBound hDis hwA hGood
    exact hh.elim (fun hh => hh.2 ⟨hEq.mp hh.1.1,hwA⟩) (fun hh => hh.2 ⟨hEq.mpr hh.1.1,hwA⟩)
  calc
    _ ≤ μ.real ((H ∩ A) ∆ (P ∩ A)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hH.inter hAm).nullMeasurableSet
        (hP.inter hAm).nullMeasurableSet
    _ ≤ μ.real (⋃ i, A ∩ (anyAnnularTrial (x i) t n)ᶜ) := measureReal_mono hSub
    _ ≤ ∑ i, μ.real (A ∩ (anyAnnularTrial (x i) t n)ᶜ) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, μ.real A * (1-q)^n :=
      Finset.sum_le_sum (fun i _ => measureReal_condition_inter_noAnnularTrial_le p (x i) hS hA hiA
        (by omega) hq (hRSW i))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

#print axioms euclideanJointCutoff_subset_jointLocatedPointArms
#print axioms measureReal_jointCutoff_compare_proxy_on_arms

end KiwiLean.R404.Triangular
