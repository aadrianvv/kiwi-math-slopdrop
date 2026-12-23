import KiwiLean.R404.Dec23PeriodicProjectedPivot
import KiwiLean.R404.Dec23PeriodicChartLaw
/-! Genuine finite-torus site pivotal probabilities have the ordinary
infinite-plane four-arm price, independent of the number and length
of lifted paths, including sites on a fundamental-cell edge. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function MeasureTheory GPSLocal PlaneCell Pivotal
open scoped ENNReal Classical

def rayFlank {w:Config}{i:Site}{t:ℕ}{s:Fin 6} (A:Ray w true i (starRay i s) t):OpenFlank w i t:=
  ⟨A.region,starRay i s,A.target,fun z hz=>(A.good z hz).2,adjacent_latticeDist_le_one (adjacent_starRay _ _),A.far,A.walk⟩

theorem rays_give_true_four {w v:Config}{i:Site}{t:ℕ} (H:CyclicRays w i t)
    (same:Set.EqOn w v ((boxAround i t) \ {i})):FourBox v i t:=by
  let L:=H.whiteA.recolor same
  let R:=H.whiteB.recolor same
  let G:=H.blackJ.recolor same
  let J:=H.blackK.recolor same
  apply join_closed (white_pair_bundle (rayFlank L) (rayFlank R) H.whites)
  exact ⟨G.region,J.region,_,_,G.target,J.target,H.blacks,fun z hz=>(G.good z hz).2,fun z hz=>(J.good z hz).2,
         adjacent_latticeDist_le_one (adjacent_starRay _ _),adjacent_latticeDist_le_one (adjacent_starRay _ _),
         G.far,J.far,G.walk,J.walk⟩

def positiveContact {Γ:Type*} [AddCommGroup Γ] (π:Site→+Γ) (A B:Set Γ) (a:Γ):Set (Γ→Bool):=
  {w|projectedConnection π A B (update w a true) ∧ ¬projectedConnection π A B (update w a false)}

theorem positiveContact_subset {Γ:Type*} [AddCommGroup Γ] (π:Site→+Γ) (A B:Set Γ) (i:Site){t:ℕ} (t2:2≤t)
    (separated:Disjoint (boxAround i (t+1)) ((π ⁻¹' A)∪(π ⁻¹' B))) (chart:Set.InjOn π (boxAround i t)):
    positiveContact π A B (π i)⊆{w|FourBox (broadcast π w) i t}:=by
  intro w yes
  obtain ⟨H⟩:=periodic_pivot_has_physical_rays π A B w i t2 separated yes.1 yes.2
  apply rays_give_true_four H
  intro z hz
  have inside:i∈boxAround i t:=by simp [boxAround,latticeDist,siteRadius]
  have ne:π z≠π i:=fun eq=>hz.2 (chart hz.1 inside eq)
  simp only [broadcast,Function.comp_apply,Function.update_of_ne ne]

theorem physical_torus_pivotal_price {Γ:Type*} [AddCommGroup Γ] (π:Site→+Γ) (A B:Set Γ) (i:Site){t:ℕ} (t2:2≤t)
    (separated:Disjoint (boxAround i (t+1)) ((π ⁻¹' A)∪(π ⁻¹' B))) (chart:Set.InjOn π (boxAround i t)) (p:Icc (0:ℝ) 1):
    (quotientBits Γ p).real (positiveContact π A B (π i))≤(siteLaw p).real {w|FourBox w i t}:=by
  apply (measureReal_mono (positiveContact_subset π A B i t2 separated chart) (measure_ne_top _ _)).trans_eq
  exact chart_probability π (finite_boxAround i t) chart (reads_fourBox i t) p

#print axioms positiveContact_subset
#print axioms physical_torus_pivotal_price
end KiwiLean.R404.Triangular.PeriodicPlateau