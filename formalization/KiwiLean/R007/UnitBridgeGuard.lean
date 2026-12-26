import KiwiLean.P4b.FBMContinuous
/-! A scale-free simultaneous (not pointwise) Gaussian excursion bound on one
interpolation cell. Vanishing at BOTH endpoints lets us start chaining at
dyadic level zero; no bound on a supremum of a nonmeasurable version is
assumed. It will be applied to the canonical physical one-cell defect. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Dyadic
open scoped ENNReal Topology

theorem unit_bridge_guard_uniform {Ω:Type} [MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {X:ℝ→Ω→ℝ} (continuousPath:∀w,Continuous (fun t=>X t w)) (gauss:IsGaussianProcess X P)
    (center:∀t,∫w,X t w ∂P=0) (metric:∀s t,Var[fun w=>X s w-X t w;P]≤|s-t|^((2:ℝ)*1))
    (start:X 0=ᵐ[P] fun _=>0)(finish:X 1=ᵐ[P] fun _=>0)
    (b:ℝ)(q:ℕ)(b0:0<b)(b1:b<1)(e:b^2=(2:ℝ)^(-(1:ℝ)))(rat:2*b^q<1):
    ∀c:ℝ,0<c→
      P.real {w|∃t∈Icc (0:ℝ) 1,c/(1-b)<abs (X t w)}≤
        (3*KiwiLean.P4b.Dyadic.moment q/(1-2*b^q))/c^q:=by
  intro c c0
  have B:=gaussian_bound gauss center metric b0 e q
  have S:{w|∃t∈Icc (0:ℝ) 1,c/(1-b)<abs (X t w)}≤ᵐ[P] {w|¬Guard 1 b c (fun t=>X t w)}:=by
    filter_upwards [start,finish] with w z o
    rintro ⟨t,xt,large⟩ guard
    have H:abs t≤(1:ℕ):=by simpa only [abs_of_nonneg xt.1,Nat.cast_one] using xt.2
    have E:extension (fun a=>X a w) t=X t w:=
      tendsto_nhds_unique (guard.limit b0.le b1 c0.le H) ((continuousPath w).tendsto t |>.comp (grid_limit t))
    have Z:X (grid 0 t) w=0:=by
      rcases lt_or_eq_of_le xt.2 with lt|rfl
      · have fl:⌊t⌋=0:=Int.floor_eq_zero_iff.mpr ⟨xt.1,lt⟩
        simpa [grid,point,cell,fl] using z
      · simpa [grid,point,cell] using o
    have err:=guard.error b0.le b1 c0.le H 0
    rw [E,Z,Real.dist_eq,zero_sub,abs_neg,pow_zero,mul_one] at err
    exact large.not_ge err
  have M:=ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae S)
  change P.real _≤P.real _ at M
  refine M.trans ?_
  simpa only [Nat.cast_one, mul_one,show (2:ℝ)+1=3 by norm_num] using
    B.tail b0.le (moment_nonneg q) rat 1 c0
#print axioms unit_bridge_guard_uniform
end KiwiLean.R007.BlockApprox
