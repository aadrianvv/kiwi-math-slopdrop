import KiwiLean.R400.FixedCountContourBound
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Actual subsequential holomorphic compactness of the fixed-count family

The exact contour bounds give closed-disk bounds by the maximum
principle. Cauchy's derivative estimate gives uniform local
equicontinuity, so Arzelà–Ascoli yields compactness on compacta,
and the genuine Weierstrass theorem preserves holomorphy.
The theorem does not assert persistence of the multiplicities.
-/

namespace KiwiLean.R400.FixedCountAnalyticLimit

open Complex Set Metric Filter Topology
open scoped Topology
open FixedMarkedFactorization FixedCountContourBound

noncomputable section

theorem uniform_fixed_count_closedBall_bound {R r : ℝ}
    (large : 39<R) (r₀ : 0<r) (rR : r<R) :
    ∃ M : ℝ, 0≤M ∧ ∀ {f : ℂ→ℂ} {a b c : ℂ}, MarkedData R f a b c →
      ∀ z∈closedBall (0:ℂ) r, ‖f z‖≤M := by
  let s := (max r 1+R)/2
  have maxR : max r 1<R := max_lt rR (by linarith)
  have rs : r<s := by dsimp [s]; linarith [le_max_left r 1]
  have oneS : 1<s := by dsimp [s]; linarith [le_max_right r 1]
  have sR : s<R := by dsimp [s]; linarith
  have sp := r₀.trans rs
  obtain ⟨M,Mnon,hM⟩ := uniform_fixed_count_contour_bound large oneS sR
  refine ⟨M,Mnon,?_⟩
  intro f a b c marks z hz
  have D : closure (ball (0:ℂ) s) ⊆ ball 0 R := by
    rw [closure_ball _ sp.ne']
    intro u hu
    exact mem_ball.mpr ((mem_closedBall.mp hu).trans_lt sR)
  have dif : DiffContOnCl ℂ f (ball (0:ℂ) s) :=
    (marks.analytic.differentiableOn.mono D).diffContOnCl
  have zIn : z∈closure (ball (0:ℂ) s) := by
    rw [closure_ball _ sp.ne']
    exact closedBall_subset_closedBall rs.le hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball dif _ zIn
  intro w hw
  rw [frontier_ball _ sp.ne',mem_sphere,dist_zero_right] at hw
  exact hM marks w hw

/-- The usual locally bounded holomorphic compactness argument, with
Cauchy's estimate used on an actual smaller ball about each point. -/
theorem exists_analytic_subsequence_of_local_disk_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [ProperSpace E] [CompleteSpace E] {R : ℝ}
    (F : ℕ→ℂ→E) (analytic : ∀ n, AnalyticOnNhd ℂ (F n) (ball (0:ℂ) R))
    (bounded : ∀ ρ : ℝ, 0<ρ → ρ<R → ∃ M : ℝ, 0≤M ∧
      ∀ n z, z∈closedBall (0:ℂ) ρ → ‖F n z‖≤M) :
    ∃ (s : ℕ→ℕ) (g : ℂ→E), StrictMono s ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) R) ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) g atTop (ball (0:ℂ) R) := by
  classical
  let U := ball (0:ℂ) R
  let _ : LocallyCompactSpace U := isOpen_ball.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let fs : ℕ→C(U,E) := fun n =>
    ⟨fun z => F n z,continuousOn_iff_continuous_domRestrict.mp (analytic n).continuousOn⟩
  let A := range fs
  have equi : Equicontinuous (fun g : A => ((g: C(U,E)) : U→E)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε ep
    have xn : ‖(x:ℂ)‖<R := by simpa only [U,mem_ball,dist_zero_right] using x.2
    let d := (R-‖(x:ℂ)‖)/4
    have dp : 0<d := by dsimp [d]; linarith
    let ρ := ‖(x:ℂ)‖+2*d
    have ρp : 0<ρ := by dsimp [ρ]; positivity
    have ρR : ρ<R := by dsimp [ρ,d]; linarith
    obtain ⟨M,Mnon,Mbound⟩ := bounded ρ ρp ρR
    let C := M/d
    have Cp : 0≤C := div_nonneg Mnon dp.le
    have localCauchy (n : ℕ) (y : ℂ) (hy : y∈ball (x:ℂ) d) :
        ‖deriv (F n) y‖≤C := by
      have sub (w : ℂ) (hw : w∈closedBall y d) : w∈closedBall (0:ℂ) ρ := by
        rw [mem_closedBall,dist_zero_right]
        have wd := mem_closedBall.mp hw
        have yd := mem_ball.mp hy
        have tri := dist_triangle4 w y (x:ℂ) 0
        rw [dist_zero_right,dist_zero_right] at tri
        dsimp [ρ]
        linarith
      have inU (w : ℂ) (hw : w∈closedBall y d) : w∈U := by
        have norm := mem_closedBall.mp (sub w hw)
        exact mem_ball.mpr (norm.trans_lt ρR)
      have dif : DiffContOnCl ℂ (F n) (ball y d) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball _ dp.ne']
        exact (analytic n).differentiableOn.mono inU
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le dp dif
        (fun w hw => Mbound n w (sub w (sphere_subset_closedBall hw)))
    let δ := min d (ε/(C+1))
    have Cp1 : 0<C+1 := by linarith
    refine ⟨δ,lt_min dp (div_pos ep Cp1),?_⟩
    intro y hy g
    obtain ⟨n,hn⟩ := g.2
    have de : dist (y:ℂ) (x:ℂ)<δ := hy
    have yBall : (y:ℂ)∈ball (x:ℂ) d := mem_ball.mpr (de.trans_le (min_le_left _ _))
    have xBall : (x:ℂ)∈ball (x:ℂ) d := mem_ball_self dp
    have differentiable (u : ℂ) (hu : u∈ball (x:ℂ) d) : DifferentiableAt ℂ (F n) u := by
      have normU : ‖u‖<R := by
        have a := mem_ball.mp hu
        have b := dist_triangle u (x:ℂ) 0
        rw [dist_zero_right,dist_zero_right] at b
        dsimp [d] at a
        linarith
      exact (analytic n u (by rwa [mem_ball,dist_zero_right])).differentiableAt
    have distBound : dist (F n x) (F n y)≤C*dist (y:ℂ) (x:ℂ) := by
      rw [dist_comm (F n x),dist_eq_norm,dist_eq_norm]
      exact Convex.norm_image_sub_le_of_norm_deriv_le differentiable (localCauchy n) (convex_ball _ _) xBall yBall
    have dε := de.trans_le (min_le_right d (ε/(C+1)))
    have less : C*dist (y:ℂ) (x:ℂ)<ε := by
      have q := (lt_div_iff₀ Cp1).1 dε
      nlinarith [dist_nonneg (x:=(y:ℂ)) (y:=(x:ℂ))]
    change dist ((g:C(U,E)) x) ((g:C(U,E)) y)<ε
    rw [← hn]
    exact distBound.trans_lt less
  have pointwise (x : U) : ∃ K : Set E, IsCompact K ∧ ∀ g∈A, (g : C(U,E)) x∈K := by
    have xn : ‖(x:ℂ)‖<R := by simpa only [U,mem_ball,dist_zero_right] using x.2
    let ρ := (‖(x:ℂ)‖+R)/2
    have Rp : 0<R := (norm_nonneg _).trans_lt xn
    obtain ⟨M,_,bound⟩ := bounded ρ (by dsimp [ρ]; positivity) (by dsimp [ρ]; linarith)
    refine ⟨closedBall 0 M,isCompact_closedBall _ _,?_⟩
    rintro g ⟨n,rfl⟩
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact bound n _ (mem_closedBall.mpr
      (by rw [dist_zero_right]; dsimp [ρ]; linarith)))
  have closedMap : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(U,E)→UniformOnFun U E {K | IsCompact K}) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have compact : IsCompact (closure A) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖:={K : Set U | IsCompact K}) (F:=fun g : C(U,E) => (g : U→E))
      (fun _ h => h) closedMap
    · exact fun K _ => equi.equicontinuousOn K
    · exact fun _ _ x _ => pointwise x
  obtain ⟨g,gIn,s,ss,slim⟩ := compact.tendsto_subseq (fun n => subset_closure ⟨n,rfl⟩)
  let G : ℂ→E := fun w => if hw : w∈U then g ⟨w,hw⟩ else 0
  have locally : TendstoLocallyUniformlyOn (fun n => F (s n)) G atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have limit := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp slim
    exact limit.congr_right (fun x => by simp [G,x.2])
  exact ⟨s,G,ss,(locally.differentiableOn (.of_forall fun n => (analytic (s n)).differentiableOn)
    isOpen_ball).analyticOnNhd isOpen_ball,locally⟩

theorem exists_locally_uniform_limit_of_fixed_count_sequence {R : ℝ}
    (large : 39<R) (F : ℕ→ℂ→ℂ) (a b c : ℕ→ℂ)
    (marks : ∀ n, MarkedData R (F n) (a n) (b n) (c n)) :
    ∃ (s : ℕ→ℕ) (g : ℂ→ℂ), StrictMono s ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) R) ∧
      TendstoLocallyUniformlyOn (fun n => F (s n)) g atTop (ball (0:ℂ) R) := by
  apply exists_analytic_subsequence_of_local_disk_bounds F (fun n => (marks n).analytic)
  intro r rp rR
  obtain ⟨M,Mnon,bound⟩ := uniform_fixed_count_closedBall_bound large rp rR
  exact ⟨M,Mnon,fun n z hz => bound (marks n) z hz⟩

end
end KiwiLean.R400.FixedCountAnalyticLimit
