import KiwiLean.R404.Dec23LogFreeFisherSites
import KiwiLean.R404.Dec23PhysicalVolumeFourier
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.GlobalLowest
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm RectangleCrossing BoardExposure RectPivotal
open scoped ENNReal Classical Topology
theorem log_free_fisher {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℝ→Icc (0:ℝ) 1)
    (small:Tendsto (fun R:ℝ=>|2*(p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0)):FisherGeometry p:=
  log_free_fisher_sites cp lim p small

theorem log_free_upper_tail {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℝ→Icc (0:ℝ) 1)
    (small:Tendsto (fun R:ℝ=>|2*(p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0))
    (j:ℕ){a:ℝ}(ap:0<a):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ R:ℝ in atTop, ∀ n:ℕ, ⌊R^volumeExponent*a⌋₊≤n →
      R^(armExponent+volumeExponent*(1+(j:ℝ)))*|diff j (fullVolumeMass (p R)) n|≤B:=by
  have sides:∀s:ℕ,0<s→CrosscutTwoSides s:=fun _ hs r=>
    ⟨(r.trace_subset_both_closures hs).1,(r.trace_subset_both_closures hs).2,r.upper_lower_disjoint⟩
  exact physical_fisher_upper_volume simpleOuterFaceBoundary sides p (log_free_fisher_sites cp lim p small) j ap

def pickedBias (p:ℕ→Icc (0:ℝ) 1)(R:ℝ):Icc (0:ℝ) 1:=p ⌊R^volumeExponent⌋₊
def naturalScale (n:ℕ):ℝ:=(n:ℝ)^(48/91:ℝ)
theorem natural_power (n:ℕ):(naturalScale n)^volumeExponent=(n:ℝ):=by
  rw [naturalScale,←Real.rpow_mul (Nat.cast_nonneg _),show (48/91:ℝ)*volumeExponent=1 by norm_num [volumeExponent],Real.rpow_one]

theorem picked_tilt (p:ℕ→Icc (0:ℝ) 1)
    (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0)):
    Tendsto (fun R:ℝ=>|2*(pickedBias p R:ℝ)-1| *R^(91/96:ℝ)) atTop (𝓝 0):=by
  let n:=fun R:ℝ=>⌊R^volumeExponent⌋₊
  have grows:Tendsto (fun R:ℝ=>R^volumeExponent) atTop atTop:=tendsto_rpow_atTop (by norm_num [volumeExponent])
  have ng:Tendsto n atTop atTop:=tendsto_nat_floor_atTop.comp grows
  apply squeeze_zero' _ _ (show Tendsto (fun R:ℝ=>2*(|2*(p (n R):ℝ)-1| *sqrt (n R))) atTop (𝓝 0) from
    by simpa only [mul_zero,Function.comp_def] using (small.comp ng).const_mul 2)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R rz;exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg rz _)
  · filter_upwards [eventually_ge_atTop (1:ℝ),ng.eventually_ge_atTop 1] with R r1 big
    have rz:0<R:=zero_lt_one.trans_le r1
    have vol:R^(91/96:ℝ)*R^(91/96:ℝ)=R^volumeExponent:=by rw [←Real.rpow_add rz];congr 1;norm_num [volumeExponent]
    have n1:1≤(n R:ℝ):=by exact_mod_cast big
    have root:R^(91/96:ℝ)≤2*sqrt (n R):=by
      apply (sq_le_sq₀ (Real.rpow_nonneg rz.le _) (by positivity)).mp
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n R)),vol,Nat.lt_floor_add_one (R^volumeExponent),n1]
    calc _≤|2*(p (n R):ℝ)-1| *(2*sqrt (n R)):=mul_le_mul_of_nonneg_left root (abs_nonneg _)
         _=_:=by ring

theorem log_free_cardinal_derivatives {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(p:ℕ→Icc (0:ℝ) 1)
    (small:Tendsto (fun n:ℕ=>|2*(p n:ℝ)-1| *sqrt n) atTop (𝓝 0))(j:ℕ):
    ∃B:ℝ,0≤B ∧ ∀ᶠn:ℕ in atTop,∀m:ℕ,n≤m→
       (n:ℝ)^(96/91+(j:ℝ))*|diff j (fullVolumeMass (p n)) m|≤B:=by
  obtain ⟨B,B0,H⟩:=log_free_upper_tail cp lim (pickedBias p) (picked_tilt p small) j (by norm_num:(0:ℝ)<1)
  have grow:Tendsto naturalScale atTop atTop:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<48/91)).comp tendsto_natCast_atTop_atTop
  refine ⟨B,B0,?_⟩
  filter_upwards [grow.eventually H] with n hn
  intro m nm
  have bound:=hn m (by simpa only [natural_power,mul_one,Nat.floor_natCast] using nm)
  have pow:(naturalScale n)^(armExponent+volumeExponent*(1+(j:ℝ)))=(n:ℝ)^(96/91+(j:ℝ)):=by
    rw [naturalScale,←Real.rpow_mul (Nat.cast_nonneg _)];congr 1
    norm_num [armExponent,volumeExponent];ring
  simpa only [pow,pickedBias,natural_power,Nat.floor_natCast] using bound

#print axioms log_free_cardinal_derivatives
end KiwiLean.R404.Triangular.RecordCross