import KiwiLean.R404.TriangularArmIndependence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic

/-! R404 VOLUME §1: exact expansion of the moment of the
whole-plane origin cluster truncated to the literal max-norm box.
Ordered tuples include all repeated points. The origin may be
adjoined for positive moments without conditioning it open. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

instance latticeBoxFintype (r : ℝ) : Fintype (latticeBox r) :=
  (finite_latticeBox r).fintype

def jointOrigin {ι : Type*} (x : ι → Site) : Set Config :=
  {ω | ∀ i, x i ∈ originCluster ω}

theorem measurableSet_jointOrigin {ι : Type*} [Countable ι] (x : ι → Site) :
    MeasurableSet (jointOrigin x) := by
  have he : jointOrigin x = ⋂ i, {ω | x i ∈ originCluster ω} := by
    ext ω; simp [jointOrigin]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_mem_originCluster (x i)

theorem origin_mem_of_mem_originCluster {ω : Config} {x : Site} (hx : x ∈ originCluster ω) :
    (0 : Site) ∈ originCluster ω :=
  mem_originCluster_iff_walk.mpr (Walk.refl (mem_originCluster_iff_walk.mp hx).1)

theorem jointOrigin_cons_zero_eq {m : ℕ} (hm : 0 < m) (x : Fin m → Site) :
    jointOrigin (Fin.cons 0 x) = jointOrigin x := by
  ext ω
  constructor
  · intro h i
    exact h i.succ
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact origin_mem_of_mem_originCluster (h ⟨0,hm⟩)
    · exact h j

theorem truncatedVolume_eq_sum_site_indicators (r : ℝ) (ω : Config) :
    truncatedVolume r ω =
      ∑ x : latticeBox r, ({ω' | x.val ∈ originCluster ω'} : Set Config).indicator (fun _ => (1 : ℝ)) ω := by
  let B : Finset (latticeBox r) := Finset.univ.filter (fun x => x.val ∈ originCluster ω)
  have he : ((B.image (Subtype.val : latticeBox r → Site) : Finset Site) : Set Site) =
      originCluster ω ∩ latticeBox r := by
    ext x
    simp only [Finset.coe_image,mem_image,Finset.mem_coe,B,Finset.mem_filter,
      Finset.mem_univ,true_and,mem_inter_iff]
    exact ⟨fun ⟨y,hy,hyx⟩ => ⟨hyx ▸ hy,hyx ▸ y.property⟩,
      fun ⟨hx,hxr⟩ => ⟨⟨x,hxr⟩,hx,rfl⟩⟩
  have hcard : (originCluster ω ∩ latticeBox r).ncard = B.card := by
    rw [← he,Set.ncard_coe_finset]
    exact Finset.card_image_of_injective B Subtype.val_injective
  calc
    truncatedVolume r ω = (B.card : ℝ) := by
      unfold truncatedVolume
      exact congrArg Nat.cast hcard
    _ = ∑ x ∈ B, (1 : ℝ) := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by
      rw [show B = Finset.univ.filter (fun x => x.val ∈ originCluster ω) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x.val ∈ originCluster ω <;> simp [h]

theorem prod_site_indicators_eq_joint {ι : Type*} [Fintype ι] (x : ι → Site) (ω : Config) :
    (∏ i, ({ω' | x i ∈ originCluster ω'} : Set Config).indicator (fun _ => (1 : ℝ)) ω) =
      (jointOrigin x).indicator (fun _ => (1 : ℝ)) ω := by
  by_cases h : ω ∈ jointOrigin x
  · rw [indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ => indicator_of_mem (show ω ∈ {ω' | x i ∈ originCluster ω'} from h i) _
  · rw [indicator_of_notMem h]
    have h' : ∃ i, x i ∉ originCluster ω := not_forall.mp h
    obtain ⟨i,hi⟩ := h'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (show ω ∉ {ω' | x i ∈ originCluster ω'} from hi) _)

theorem truncatedVolume_pow_eq_joint_sum (r : ℝ) (m : ℕ) (ω : Config) :
    truncatedVolume r ω ^ m =
      ∑ x : Fin m → latticeBox r, (jointOrigin (fun i => (x i).val)).indicator (fun _ => (1 : ℝ)) ω := by
  rw [truncatedVolume_eq_sum_site_indicators]
  have hProd (z : ℝ) : z^m = ∏ _i : Fin m, z := by simp
  rw [hProd,Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => prod_site_indicators_eq_joint (fun i => (x i).val) ω

theorem integral_truncatedVolume_pow_eq_joint_sum (r : ℝ) (m : ℕ) (μ : Measure Config) [IsFiniteMeasure μ] :
    (∫ ω, truncatedVolume r ω ^ m ∂μ) =
      ∑ x : Fin m → latticeBox r, μ.real (jointOrigin (fun i => (x i).val)) := by
  simp_rw [truncatedVolume_pow_eq_joint_sum]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun x _ => integral_indicator_one (measurableSet_jointOrigin _)
  · exact fun x _ => (integrable_const 1).indicator (measurableSet_jointOrigin _)

/-- The literal anchored tuple expansion used by VOLUME (2)–(4).
There is no distinctness hypothesis, even at site zero. -/
theorem integral_truncatedVolume_pow_eq_anchored_sum (r : ℝ) {m : ℕ} (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) :
    (∫ ω, truncatedVolume r ω ^ m ∂siteLaw p) =
      ∑ x : Fin m → latticeBox r, (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => (x i).val))) := by
  rw [integral_truncatedVolume_pow_eq_joint_sum]
  simp_rw [jointOrigin_cons_zero_eq hm]

#print axioms truncatedVolume_pow_eq_joint_sum
#print axioms integral_truncatedVolume_pow_eq_anchored_sum

end KiwiLean.R404.Triangular
