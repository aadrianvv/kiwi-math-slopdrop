import KiwiLean.R404.TileImprove

/-! An explicit omitted-value inequality forces every fixed
subdisk to lie in the images of a maximizing sequence eventually. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {V : Set Site}

theorem penalty {t s K r d : ℝ} (t0 : 0 ≤ t) (t1 : t < 1)
    (low : t^2 ≤ r) (high : r < 1) (gain : 2*t*s = (1+t^2)*d)
    (cap : s ≤ K) (bound : d ≤ K) (pos : 0 ≤ d) :
    (1-r)^2*d ≤ 8*(K-d) := by
  have sm : 1-r ≤ 2*(1-t) := by linarith [sq_nonneg (1-t)]
  have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr high.le) sm 2) pos
  have b := mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*t by positivity)
  have c := mul_nonneg (sub_nonneg.mpr t1.le) (sub_nonneg.mpr bound)
  linear_combination a + 4*b - 4*gain + 8*c

def Exhausts (F : ℕ → ℂ → ℂ) (U : Set ℂ) : Prop :=
  (∀ i, Candidate U (F i)) ∧ ∀ r : ℝ, r < 1 →
    ∀ᶠ i in atTop, ball 0 r ⊆ F i '' U

theorem exhaust (dom : Domain V) : ∃ F, Exhausts F (tileRegion V) := by
  let U := tileRegion V
  have zero : 0 ∈ U := origin dom
  have op : IsOpen U := isOpen_interior
  have bd := slopes_bdd op zero
  obtain ⟨r,hr,rp⟩ := slopes_pos (bounded dom)
  let K := sSup (slopes U)
  have kp : 0 < K := rp.trans_le (le_csSup bd hr)
  obtain ⟨u,_,lim,mem⟩ := exists_seq_tendsto_sSup ⟨r,hr⟩ bd
  unfold slopes at mem
  change ∀ n, ∃ f, Candidate U f ∧ ‖deriv f 0‖ = u n at mem
  choose F hF slope using mem
  refine ⟨F,hF,?_⟩
  intro t ht
  have small : 8*(K-K) < (1-t)^2*K := by
    rw [sub_self,mul_zero]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr ht)) kp
  have cut : ∀ᶠ n in atTop, 8*(K-u n) < (1-t)^2*u n :=
    (Tendsto.eventually_lt
      ((tendsto_const_nhds.sub lim).const_mul 8) (lim.const_mul ((1-t)^2)) small)
  filter_upwards [cut] with n hn a ha
  by_contra miss
  have lt := mem_ball_zero_iff.mp ha
  obtain ⟨v,vp,vh,e,s,hs,g⟩ := improve dom (hF n) (lt.trans ht) miss
  rw [← slope n] at hn
  exact hn.not_ge (penalty vp vh (e.le.trans lt.le) ht g (le_csSup bd hs)
    (le_csSup bd ⟨_,hF n,rfl⟩) (norm_nonneg _))

#print axioms exhaust

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
