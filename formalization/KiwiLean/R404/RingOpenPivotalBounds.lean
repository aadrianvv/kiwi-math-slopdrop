import KiwiLean.R404.RingOpenPivotalMean
/-! All individual site prices of a strictly OPEN sample window are simultaneously bracketed by the same two ordinary disk arm probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set Filter MeasureTheory ProbabilityTheory GPSBump KiwiLean.R398.Arm Clock
open scoped ENNReal NNReal Topology BigOperators Classical
theorem open_site_sandwich {b R:ℝ}(bp:0<b)(bs:b<1/8)(rp:0<R)(big:1≤b*R){x:Site}(hx:x∈openSitesAt (b*R)):
  Clock.weight (diskExit ((1+3*b)*R))≤prob x R ∧
   prob x R ≤ Clock.weight (diskExit ((1-3*b)*R)):=by
 have rad:euclideanRadius x≤2*(b*R):=(euclideanRadius_le_two_siteRadius _).trans
   (mul_le_mul_of_nonneg_left (openSite_rad_lt bp rp hx).le (by norm_num))
 have br:3*b ≤1:=by linarith
 have deep:euclideanRadius x+1≤R:=by linarith only [big,rad,mul_le_mul_of_nonneg_right br rp.le]
 have p:=real_pivotal_sandwich deep
 refine ⟨le_trans (weight_mono ?_) p.1,le_trans p.2 (weight_mono ?_)⟩
 · intro v hv
   change R+euclideanRadius x ≤ euclideanRadius v
   nlinarith only [rad,show (1+3*b)*R ≤ euclideanRadius v from hv,mul_pos bp rp]
 intro v hv
 change (1-3*b)*R ≤ euclideanRadius v
 nlinarith only [rad,big,show R-euclideanRadius x-1 ≤ euclideanRadius v from hv]
theorem open_sum_sandwich {b R:ℝ}(bp:0<b)(bs:b<1/8)(rp:0<R)(big:1≤b*R):
 let D:=openSitesAt (b*R)
 Clock.weight (diskExit ((1+3*b)*R))*(D.card:ℝ)≤∑x∈D,prob x R ∧
  ∑x∈D,prob x R ≤ Clock.weight (diskExit ((1-3*b)*R))*(D.card:ℝ):=by
 dsimp only
 refine ⟨?_,?_⟩
 · simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (Clock.weight _) _] using
     Finset.sum_le_sum (s:=openSitesAt (b*R)) (fun x hx=>(open_site_sandwich bp bs rp big (x:=x) hx).1)
 simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (Clock.weight _) _] using
   Finset.sum_le_sum (s:=openSitesAt (b*R)) (fun x hx=>(open_site_sandwich bp bs rp big (x:=x) hx).2)
#print axioms open_sum_sandwich
end KiwiLean.R404.Triangular.PivotalTest
