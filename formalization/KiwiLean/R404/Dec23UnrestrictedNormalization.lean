import KiwiLean.R404.Dec23UnrestrictedMicroGeometry
import KiwiLean.R404.TriangularMultipointLimitInputs
/-! Remove the genuine microscopic-arm conditioning without multiplying a
small relative calibration error by b^{-k·5/48}. The needed uniform bound
comes from independent true one-arm events at a single macroscopic
separation. Supercritical paths through the infinite component are allowed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set Filter Real Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical BigOperators

def planeMass {ι:Type*}[Fintype ι](p:Icc (0:ℝ) 1)(R:ℝ)(x:ι→Site)(o:ι):ℝ:=
  R^(armExponent*(Fintype.card ι:ℝ))*(siteLaw p).real (pointLinks x o)
theorem point_subset_arms {ι:Type*}{R b:ℝ}{x:ι→Site}{z:ι→PhysicalPlane}(o:ι)
    (hFar:∀i,∃j,x j∈locatedExterior R (z i) b):pointLinks x o⊆jointLocatedPointArms R x z b:=by
  intro w h
  refine mem_iInter.mpr ?_
  intro i
  obtain ⟨j,hj⟩:=hFar i
  exact ⟨x i,Set.mem_singleton _,x j,hj,(h i).symm.trans (h j)⟩

theorem planeMass_eq_conditioned {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b : ℝ} (o:ι) (x : ι → Site) (z : ι → PhysicalPlane)
    (hFar : ∀ i, ∃ j, x j ∈ locatedExterior R (z i) b) :
    planeMass p R x o = disjointArmNormalizer p R b x z *
      ((siteLaw p)[|jointLocatedPointArms R x z b]).real (pointLinks x o) := by
  let μ := siteLaw p
  let A := jointLocatedPointArms R x z b
  let H := pointLinks x o
  have hs : A ∩ H = H := inter_eq_right.mpr (point_subset_arms o hFar)
  have he := cond_mul_eq_inter (measurableSet_jointLocatedPointArms R x z b) H μ
  change (μ[|A]) H * μ A = μ (A ∩ H) at he
  rw [hs] at he
  unfold planeMass disjointArmNormalizer
  change _ * μ.real H = _ * μ.real A * (μ[|A]).real H
  simp only [measureReal_def]
  rw [← he,ENNReal.toReal_mul]
  ring

theorem plane_normalizer_approx {ι : Type*} [Fintype ι]
    (p : Set.Icc (0 : ℝ) 1) {R b c e M : ℝ} (o:ι) (hR : 0 < R) (hb : 0 < b) (hc : 0 < c)
    (x : ι → Site) (z : ι → PhysicalPlane)
    (hx : ∀ i, dist (scaledEquilateral R (x i)) (z i) < b)
    (hDis : Pairwise fun i j => (b+R⁻¹)+(b+R⁻¹) < dist (z i) (z j))
    (hFar : ∀ i, ∃ j, x j ∈ locatedExterior R (z i) b)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (heSmall : armProductError (Fintype.card ι) e ≤ 1/2)
    (hApprox : ∀ i, |relativeLocatedArmMass p R b c (x i) (z i)-1| ≤ e)
    (hM : planeMass p R x o ≤ M) :
    |planeMass p R x o - criticalArmNormalizer (Fintype.card ι) c b *
      ((siteLaw p)[|jointLocatedPointArms R x z b]).real (pointLinks x o)| ≤
      2*M*armProductError (Fintype.card ι) e := by
  have heq := planeMass_eq_conditioned p o x z hFar
  rw [heq] at hM ⊢
  apply abs_sub_normalized_le _ measureReal_nonneg _ heSmall
    (disjointArmNormalizer_rel_error p hR hb hc x z hx hDis he₁ hApprox) hM
  · exact pow_pos (div_pos hc (Real.rpow_pos_of_pos hb _)) _
  · unfold armProductError
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) he

theorem exists_bounded_plane_mass {ι σ : Type*} [Fintype ι] [Nontrivial ι]
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {b₀ c C : ℝ} (hb₀ : 0 < b₀) (hc : 0 < c) (hC : 0 ≤ C)
    (hSep : Pairwise fun i j => 4*b₀ < dist (z i) (z j))
    (microscopic : LocatedMicroscopicArmBound f b₀ c C) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, ∀ᶠ R in atTop, planeMass ((f j).p R) R ((f j).points R) o ≤ M := by
  let b := b₀/2
  have hb : 0 < b := half_pos hb₀
  have hbsmall : b < b₀ := by dsimp [b]; linarith only [hb₀]
  let e := C*b^(3/4 : ℝ)
  let m := criticalArmNormalizer (Fintype.card ι) c b
  have hm : 0 < m := pow_pos (div_pos hc (Real.rpow_pos_of_pos hb _)) _
  have he : 0 ≤ e := mul_nonneg hC (Real.rpow_nonneg hb.le _)
  refine ⟨m*(1+e)^Fintype.card ι,mul_pos hm (pow_pos (by linarith only [he]) _),?_⟩
  intro j
  filter_upwards [eventual_multipoint_arm_geometry (f j) (half_pos hb)
    (half_lt_self hb) hbsmall hSep,microscopic j b hb hbsmall] with R ⟨hR,hx,hDis,hFar⟩ hMic
  let p := (f j).p R
  let x := (f j).points R
  have hs : pointLinks x o ⊆ jointLocatedPointArms R x z b :=
    point_subset_arms o hFar
  have hNr : disjointArmNormalizer p R b x z = m * ∏ i, relativeLocatedArmMass p R b c (x i) (z i) :=
    disjointArmNormalizer_eq_product p hR hb hc x z (fun i => (hx i).trans_lt (half_lt_self hb)) hDis
  calc
    _ ≤ disjointArmNormalizer p R b x z :=
      mul_le_mul_of_nonneg_left (measureReal_mono hs) (Real.rpow_nonneg hR.le _)
    _ = _ := hNr
    _ ≤ m * ∏ _i : ι, (1+e) := by
      apply mul_le_mul_of_nonneg_left _ hm.le
      apply Finset.prod_le_prod₀
      · intro i _
        exact div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hb.le hR.le) _) measureReal_nonneg) hc.le
      · intro i _
        have hh := (abs_le.mp (hMic i)).2
        exact (sub_le_iff_le_add.mp hh).trans (by rw [add_comm])
    _ = _ := by simp


#print axioms planeMass_eq_conditioned
#print axioms plane_normalizer_approx
#print axioms exists_bounded_plane_mass
end KiwiLean.R404.Triangular.PlaneFusion