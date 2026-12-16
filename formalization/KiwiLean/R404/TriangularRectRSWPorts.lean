
import KiwiLean.R404.TriangularRectRSWWindow
import KiwiLean.R404.TriangularShortcutUnitScales
import KiwiLean.R404.TriangularMultipointLimitInputs

/-! Exact ordinary circuit ports for the R404 SHORTCUTS and
multipoint modules. These do not assert BK, six arms, or a
limit of quad states. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory Filter
open scoped ENNReal NNReal Classical Topology
noncomputable section

theorem blocking_of_rect_arms (p : ℝ → Set.Icc (0:ℝ) 1) {Λ K B : ℝ}
    (Λ0 : 0≤Λ) (K1 : 1≤K) (B0 : 0<B)
    (near : ∀ᶠ R : ℝ in atTop, |(p R:ℝ)-1/2| ≤Λ*R^(-(3/4:ℝ)))
    (arms : ∀ᶠ R : ℝ in atTop, ∀ u : Set.Icc (0:ℝ) 1,
      (u:ℝ)∈betweenCritical (p R) ∪ betweenCritical (unitInterval.symm (p R)) →
      RectArmPower u ⌊B*R⌋₊ K) :
    ∃ q : ℝ, 0<q ∧ q≤1 ∧ ∀ a∈Ioc (0:ℝ) 1, ∀ᶠ R : ℝ in atTop, ∀ c : Site,
      q≤(siteLaw (p R)).real (closedShortcutCircuit c (4*wideIntervalStep R a)) := by
  obtain ⟨Q,R₀,Q0,R₀0,H⟩ := exists_circuit_lower_of_armWindow (A:=1) Λ0 K1 B0 one_pos
  refine ⟨min Q 1,lt_min Q0 one_pos,min_le_right _ _,?_⟩
  intro a ha
  have large : ∀ᶠ R : ℝ in atTop, 160≤R*a := by
    have h := (tendsto_const_mul_atTop_of_pos ha.1).mpr
      (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)
    simpa only [mul_comm,id_eq] using h.eventually_ge_atTop (160:ℝ)
  filter_upwards [near,arms,eventually_ge_atTop R₀,large] with R hn harr hR hRa c
  have R0 : 0<R := R₀0.trans_le hR
  have ra0 : 0≤R*a/32 := by linarith only [hRa]
  have low : 5≤wideIntervalStep R a := (Nat.le_floor_iff ra0).mpr (by norm_num; linarith only [hRa])
  have hi : ((4*wideIntervalStep R a:ℕ):ℝ)≤1*R := by
    push_cast
    have F : (wideIntervalStep R a:ℝ)≤R*a/32 := Nat.floor_le ra0
    have h : R*a≤R*1 := mul_le_mul_of_nonneg_left ha.2 R0.le
    linarith only [F,h,R0]
  exact (min_le_left _ _).trans (H hR hn harr c _ (by omega) hi).2

theorem NearCriticalMultipointPath.eventually_bounded_parameter {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : NearCriticalMultipointPath z o lam) :
    ∀ᶠ R : ℝ in atTop, |(f.p R:ℝ)-1/2| ≤(|lam|+1)*R^(-(3/4:ℝ)) := by
  have h := (Metric.tendsto_nhds.mp f.parameter_limit) 1 one_pos
  filter_upwards [h,f.parameter_eq,eventually_gt_atTop (0:ℝ)] with R hR he R0
  have h' : |f.parameter R-lam|<1 := by simpa only [Real.dist_eq] using hR
  have absP : |f.parameter R| ≤|lam|+1 := by
    calc
      _ = |(f.parameter R-lam)+lam| := by rw [sub_add_cancel]
      _ ≤ |f.parameter R-lam|+|lam| := abs_add_le _ _
      _ ≤ _ := by linarith only [h']
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg R0.le _)]
  exact mul_le_mul_of_nonneg_right absP (Real.rpow_nonneg R0.le _)

theorem ordinaryCircuit_of_rect_arms {ι σ : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} (f : σ → NearCriticalMultipointPath z o lam)
    {b₀ B K : ℝ} (hb₀ : 0<b₀) (hB : 0<B) (K1 : 1≤K)
    (arms : ∀ j, ∀ᶠ R : ℝ in atTop, ∀ u : Set.Icc (0:ℝ) 1,
      (u:ℝ)∈betweenCritical ((f j).p R) ∪ betweenCritical (unitInterval.symm ((f j).p R)) →
      RectArmPower u ⌊B*R⌋₊ K) :
    ∃ q : ℝ≥0, 0<q ∧ ∀ j b, 0<b → b<b₀ → ∀ᶠ R in atTop, ∀ (i : ι) (t : ℕ),
      20≤t → (t:ℝ)≤b*R/8 →
      (q:ℝ≥0∞)≤siteLaw ((f j).p R) (openSurroundingCircuit ((f j).points R i) t) := by
  obtain ⟨Q,R₀,Q0,R₀0,H⟩ := exists_circuit_lower_of_armWindow (A:=b₀) (Λ:=|lam|+1)
    (by positivity) K1 hB hb₀
  let q := Q.toNNReal
  have qeq : (q:ℝ)=Q := Real.coe_toNNReal _ Q0.le
  refine ⟨q,by exact_mod_cast (show (0:ℝ)<(q:ℝ) by rwa [qeq]),?_⟩
  intro j b hb hbb
  filter_upwards [(NearCriticalMultipointPath.eventually_bounded_parameter (f j)),arms j,eventually_ge_atTop R₀]
    with R hn ha hR i t ht tt
  have R0 : 0<R := R₀0.trans_le hR
  have hBR : b*R≤b₀*R := mul_le_mul_of_nonneg_right hbb.le R0.le
  have range : (t:ℝ)≤b₀*R := by
    linarith only [tt,hBR,mul_nonneg hb.le R0.le]
  have Hq := (H hR hn ha ((f j).points R i) t ht range).1
  let E := openSurroundingCircuit ((f j).points R i) t
  change (q:ℝ≥0∞)≤siteLaw ((f j).p R) E
  rw [← ENNReal.ofReal_coe_nnreal,qeq,ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),← measureReal_def]
  exact Hq

#print axioms blocking_of_rect_arms
#print axioms ordinaryCircuit_of_rect_arms

end
end KiwiLean.R404.Triangular.RectPivotal

