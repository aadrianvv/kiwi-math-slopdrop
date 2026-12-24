import KiwiLean.R404.TriangularSkeletonDrop
import KiwiLean.R404.TriangularPatchArmMoments

/-! R404 §8, (17): retain exactly the tests not reading a local
patch. The probability of the dropped root join cancels the
anchored arm cost in the numerator. The resulting constant
depends on the number of dropped tests, not on all reservoirs. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical Topology ProbabilityTheory

namespace KiwiLean.R404.Triangular

namespace SupportedColorTest

def retainNonoverlap {ι : Type*} (A : ι → SupportedColorTest) (s : Finset ι) (P : Finset Site) :
    Finset ι :=
  s.filter fun i => Disjoint (A i).sites P

theorem retainNonoverlap_subset {ι : Type*} (A : ι → SupportedColorTest) (s : Finset ι) (P : Finset Site) :
    retainNonoverlap A s P ⊆ s := Finset.filter_subset _ _

theorem retainNonoverlap_disjoint_sites {ι : Type*} (A : ι → SupportedColorTest) (s : Finset ι) (P : Finset Site) :
    Disjoint (allOf A (retainNonoverlap A s P)).sites P := by
  apply Finset.disjoint_left.mpr
  intro z hz hP
  obtain ⟨i,hi,hiz⟩ := Finset.mem_biUnion.mp hz
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp hi).2 hiz hP

end SupportedColorTest

namespace PatchSkeleton

variable {ι κ : Type*} (D : PatchSkeleton ι κ)

def retainOpen (F : Finset ι) (P : Finset Site) : Finset ι :=
  SupportedColorTest.retainNonoverlap D.opened F P
def retainClosed (G : Finset κ) (P : Finset Site) : Finset κ :=
  SupportedColorTest.retainNonoverlap D.closed G P

theorem retainOpen_subset (F : Finset ι) (P : Finset Site) : D.retainOpen F P ⊆ F :=
  SupportedColorTest.retainNonoverlap_subset _ _ _
theorem retainClosed_subset (G : Finset κ) (P : Finset Site) : D.retainClosed G P ⊆ G :=
  SupportedColorTest.retainNonoverlap_subset _ _ _

theorem retained_local_disjoint (F : Finset ι) (G : Finset κ) (P : Finset Site) :
    Disjoint (D.retained (D.retainOpen F P) (D.retainClosed G P)).sites P := by
  apply Finset.disjoint_left.mpr
  intro z hz hP
  rcases Finset.mem_union.mp hz with hz | hz
  · exact Finset.disjoint_left.mp (SupportedColorTest.retainNonoverlap_disjoint_sites D.opened F P) hz hP
  · exact Finset.disjoint_left.mp (SupportedColorTest.retainNonoverlap_disjoint_sites D.closed G P) hz hP

theorem skeleton_probability_ge_root_mul_pow (p : Set.Icc (0:ℝ) 1)
    (F : Finset ι) (G : Finset κ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {m k : ℕ}
    (hcount : F.card+G.card ≤ m*k)
    (ho : ∀ i ∈ F, q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G, q ≤ (siteLaw p).real (D.closed j).event) :
    (siteLaw p).real D.rootJoin.event * (q^m)^k ≤ (siteLaw p).real (D.skeleton F G).event := by
  have H := D.skeleton_probability_ge_few_dropped p
    (F := F) (G := G) (F' := ∅) (G' := ∅) (Finset.empty_subset _) (Finset.empty_subset _)
    hq hq' (d := m*k) (by simpa using hcount)
    (fun i hi => ho i (by simpa using hi)) (fun j hj => hc j (by simpa using hj))
  simpa [retained,SupportedColorTest.inter,SupportedColorTest.allOf,probReal_univ,pow_mul] using H

/-- Single-patch moment budget. The observable Z can depend on all
patch bits but no retained requirement; the event determining the
patch cost is never included in the conditioned record. -/
theorem conditional_patch_bound_of_local_test (p : Set.Icc (0:ℝ) 1)
    (F : Finset ι) (G : Finset κ) (P : Finset Site) {q a τ B : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hτ : 0 < τ) (hB : 0 ≤ B)
    {d : ℕ} (hcount : (F \ D.retainOpen F P).card+(G \ D.retainClosed G P).card ≤ d)
    (ho : ∀ i ∈ F \ D.retainOpen F P, q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G \ D.retainClosed G P, q ≤ (siteLaw p).real (D.closed j).event)
    (hRoot : a*τ ≤ (siteLaw p).real D.rootJoin.event)
    (hp : siteLaw p (D.skeleton F G).event ≠ 0)
    {f Z : Config → ℝ} (fI : Integrable f (siteLaw p)) (ZI : Integrable Z (siteLaw p))
    (hZ : ReadsSites P Z) (Znonneg : ∀ ω, 0 ≤ Z ω)
    (hDom : ∀ ω ∈ (D.skeleton F G).event, f ω ≤ Z ω)
    (hMoment : (∫ ω, Z ω ∂siteLaw p) ≤ B*τ) :
    (∫ ω, f ω ∂(siteLaw p)[|(D.skeleton F G).event]) ≤ B/(a*q^d) := by
  let μ := siteLaw p
  let E := (D.skeleton F G).event
  let E' := (D.retained (D.retainOpen F P) (D.retainClosed G P)).event
  have hE : MeasurableSet E := (D.skeleton F G).reads.measurableSet
  have hE' : MeasurableSet E' :=
    (D.retained (D.retainOpen F P) (D.retainClosed G P)).reads.measurableSet
  have hsubset : E ⊆ E' := D.retained_event_of_skeleton (D.retainOpen_subset F P) (D.retainClosed_subset G P)
  have hePos : 0 < μ.real E :=
    ENNReal.toReal_pos hp (measure_ne_top μ E)
  have denom : (a*τ)*q^d*μ.real E' ≤ μ.real E := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRoot (pow_nonneg hq.le _))
      measureReal_nonneg).trans (D.skeleton_probability_ge_few_dropped p
      (D.retainOpen_subset F P) (D.retainClosed_subset G P) hq.le hq' hcount ho hc)
  have mom : (∫ ω in E, f ω ∂μ) ≤ μ.real E'* (B*τ) := by
    have H₁ : (∫ ω in E, f ω ∂μ) ≤ ∫ ω in E', Z ω ∂μ := by
      rw [← integral_indicator hE,← integral_indicator hE']
      apply integral_mono (fI.indicator hE) (ZI.indicator hE')
      intro x
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx,indicator_of_mem (hsubset hx)]
        exact hDom x hx
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ => Znonneg _) _
    refine H₁.trans ?_
    have he := siteLaw_setIntegral_mul_of_disjoint_reads p (D.retained_local_disjoint F G P)
      (D.retained (D.retainOpen F P) (D.retainClosed G P)).reads hZ
    change (∫ ω in E', Z ω ∂μ) = μ.real E' * ∫ ω, Z ω ∂μ at he
    rw [he]
    exact mul_le_mul_of_nonneg_left hMoment measureReal_nonneg
  change (∫ ω, f ω ∂μ[|E]) ≤ B/(a*q^d)
  rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ hePos).mpr
  calc
    _ ≤ μ.real E'*(B*τ) := mom
    _ = (B/(a*q^d))*((a*τ)*q^d*μ.real E') := by field_simp [ha.ne',hq.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left denom (by positivity)

/-- Unanchored patches pay for the removed root join with a separate
necessary arm on disjoint coordinates. For the patch at the origin,
use the preceding theorem directly with a local anchored tuple test. -/
theorem conditional_patch_bound_of_independent_arm (p : Set.Icc (0:ℝ) 1)
    (F : Finset ι) (G : Finset κ) {S T : Finset Site} (hST : Disjoint S T)
    {A : Set Config} (hA : EventReads S A)
    {q a τ B C : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (ha : 0 < a) (hτ : 0 < τ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {d : ℕ}
    (hcount : (F \ D.retainOpen F (S∪T)).card+(G \ D.retainClosed G (S∪T)).card ≤ d)
    (ho : ∀ i ∈ F \ D.retainOpen F (S∪T), q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G \ D.retainClosed G (S∪T), q ≤ (siteLaw p).real (D.closed j).event)
    (hRoot : a*τ ≤ (siteLaw p).real D.rootJoin.event)
    (hPay : (siteLaw p).real A ≤ C*τ)
    (hp : siteLaw p (D.skeleton F G).event ≠ 0)
    {f Z : Config → ℝ} (fI : Integrable f (siteLaw p)) (ZI : Integrable Z (siteLaw p))
    (hZ : ReadsSites T Z) (Znonneg : ∀ ω, 0 ≤ Z ω)
    (hDom : ∀ ω ∈ (D.skeleton F G).event, ω ∈ A ∧ f ω ≤ Z ω)
    (hMoment : (∫ ω, Z ω ∂siteLaw p) ≤ B) :
    (∫ ω, f ω ∂(siteLaw p)[|(D.skeleton F G).event]) ≤ (C*B)/(a*q^d) := by
  have H : (∫ ω, A.indicator Z ω ∂siteLaw p) ≤ (C*B)*τ := by
    rw [integral_indicator hA.measurableSet,siteLaw_setIntegral_mul_of_disjoint_reads p hST hA hZ]
    calc
      _ ≤ C*τ*B := mul_le_mul hPay hMoment (integral_nonneg Znonneg) (mul_nonneg hC hτ.le)
      _ = _ := by ring
  exact D.conditional_patch_bound_of_local_test p F G (S∪T) hq hq' ha hτ (mul_nonneg hC hB)
    hcount ho hc hRoot hp fI (ZI.indicator hA.measurableSet) (hA.indicator hZ)
    (indicator_nonneg (fun _ _ => Znonneg _))
    (fun x hx => by rw [indicator_of_mem (hDom x hx).1]; exact (hDom x hx).2) H

end PatchSkeleton

theorem fullPlaneArm_reads (x : Site) (L : ℕ) :
    EventReads (finite_boxAround x L).toFinset (fullPlaneArm x L) := by
  intro a b hab
  rw [fullPlaneArm_eq_preimage_box]
  change ((fun v : boxAround x L => a v.val) ∈ localBoxArm x L) =
    ((fun v : boxAround x L => b v.val) ∈ localBoxArm x L)
  congr 1
  funext v
  exact hab ((finite_boxAround x L).mem_toFinset.mpr v.property)

theorem patchArmCount_reads (z : Site) (M : ℕ) :
    ReadsSites (finite_boxAround z (2*M)).toFinset (patchArmCount z M) := by
  intro a b hab
  apply Finset.sum_congr rfl
  intro x _
  have sub : (finite_boxAround (z+x.val) M).toFinset ⊆ (finite_boxAround z (2*M)).toFinset := by
    intro w hw
    apply (finite_boxAround z (2*M)).mem_toFinset.mpr
    have h₁ : latticeDist z (z+x.val) ≤ M := by
      have H : latticeDist z (z+x.val) = latticeDist 0 x.val := by
        simpa only [add_zero] using latticeDist_add_left z 0 x.val
      rw [H]
      exact x.property
    have h₂ : latticeDist (z+x.val) w ≤ M := (finite_boxAround (z+x.val) M).mem_toFinset.mp hw
    have := latticeDist_triangle z (z+x.val) w
    change latticeDist z w ≤ 2*M
    omega
  exact (((fullPlaneArm_reads (z+x.val) M).indicator_const 1).mono sub) hab

#print axioms PatchSkeleton.skeleton_probability_ge_root_mul_pow
#print axioms PatchSkeleton.conditional_patch_bound_of_independent_arm
#print axioms patchArmCount_reads

end KiwiLean.R404.Triangular

