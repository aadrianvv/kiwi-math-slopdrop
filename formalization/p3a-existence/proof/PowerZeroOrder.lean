import IndicatorAnalytic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Order
namespace KiwiLean.P3a
open scoped BigOperators
open Filter

noncomputable def powerDifference (k : ℕ) (b z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k,z^j*b^(k-1-j)

theorem powerDifference_mul (k : ℕ) (b z : ℂ) :
    (z-b)*powerDifference k b z=z^k-b^k := by
  rw [mul_comm]
  exact geom_sum₂_mul z b k

theorem powerDifference_analytic (k : ℕ) (b a : ℂ) :
    AnalyticAt ℂ (powerDifference k b) a := by
  unfold powerDifference
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_id.pow j).mul analyticAt_const

theorem powerDifference_at_nonzero {k : ℕ} (hk : k≠0) {b : ℂ} (hb : b≠0) :
    powerDifference k b b≠0 := by
  unfold powerDifference
  rw [geom_sum₂_self]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk) (pow_ne_zero _ hb)

/-- Nonzero power maps have nonzero derivative. This makes the order of
a local zero invariant under replacing the argument by a positive power. -/
theorem local_order_comp_power {F : ℂ→ℂ} {b : ℂ} {k n : ℕ} (hk : k≠0) (hb : b≠0)
    {g : ℂ→ℂ} (hg : AnalyticAt ℂ g (b^k)) (hgn : g (b^k)≠0)
    (h : ∀ᶠ z in nhds (b^k), F z=(z-b^k)^n • g z) :
    ∃ G : ℂ→ℂ, AnalyticAt ℂ G b ∧ G b≠0 ∧
      ∀ᶠ z in nhds b,F (z^k)=(z-b)^n • G z := by
  let G (z : ℂ) := (powerDifference k b z)^n*g (z^k)
  have hp : AnalyticAt ℂ (fun z : ℂ=>z^k) b := analyticAt_id.pow k
  have hg' : AnalyticAt ℂ (fun z : ℂ=>g (z^k)) b := AnalyticAt.comp (f:=fun z : ℂ=>z^k) hg hp
  refine ⟨G,((powerDifference_analytic k b b).pow n).mul hg',?_,?_⟩
  · exact mul_ne_zero (pow_ne_zero _ (powerDifference_at_nonzero hk hb)) hgn
  · have he : F =ᶠ[nhds (b^k)] (fun z=>(z-b^k)^n • g z) := h
    have H := he.comp_tendsto hp.continuousAt
    filter_upwards [H] with z hz
    change F (z^k)=(z^k-b^k)^n • g (z^k) at hz
    rw [hz,←powerDifference_mul k b z,mul_pow,smul_eq_mul,smul_eq_mul]
    exact mul_assoc _ _ _

theorem orderAt_finset_product {ι : Type*} (P : ι→ℂ→ℂ) (s : Finset ι) (a : ℂ)
    (h : ∀ i∈s,AnalyticAt ℂ (P i) a) :
    analyticOrderAt (fun z=>∏ i∈s,P i z) a = ∑ i∈s,analyticOrderAt (P i) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,analyticOrderAt_eq_zero]
    exact Or.inr one_ne_zero
  | insert i s hi ih =>
    have H (j : ι) (hj : j∈s) := h j (Finset.mem_insert_of_mem hj)
    have ha : AnalyticAt ℂ (fun z=>∏ j∈s,P j z) a := Finset.analyticAt_fun_prod s H
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    change analyticOrderAt (P i * (fun z=>∏ j∈s,P j z)) a=_
    rw [analyticOrderAt_mul (h i (Finset.mem_insert_self _ _)) ha,ih H]

/-- At each nonzero point in the disk the numerator's analytic vanishing
order is the sum of the indicator-series orders at the weighted powers. -/
theorem weighted_product_orders {ι : Type*} [Fintype ι] {w : ι→ℕ}
    (hw : ∀ i,0<w i) (A : Set ℕ) {Q : Polynomial ℤ}
    (h : ∀ z : ℂ, ‖z‖< 1 →
      (1-z)*(∏ i,evalAbsSeries (characteristicSeries A) (z^(w i))) =
        Q.eval₂ (Int.castRingHom ℂ) z)
    (a : ℂ) (ha : ‖a‖<1) (han : a≠0) :
    analyticOrderAt (fun z : ℂ=>Q.eval₂ (Int.castRingHom ℂ) z) a =
      ∑ i,analyticOrderAt (evalAbsSeries (characteristicSeries A)) (a^(w i)) := by
  let F := evalAbsSeries (characteristicSeries A)
  let P (i : ι) (z : ℂ) := F (z^(w i))
  have an (i : ι) : AnalyticAt ℂ (P i) a := by
    have H : a^(w i)∈Metric.ball (0:ℂ) 1 := by
      simp only [Metric.mem_ball,dist_zero_right,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ha (hw i).ne'
    exact AnalyticAt.comp (f:=fun z : ℂ=>z^(w i))
      (characteristic_analytic_on_disk A _ H) (analyticAt_id.pow _)
  have he : (fun z : ℂ=>(1-z)*(∏ i,P i z)) =ᶠ[nhds a] (fun z : ℂ=>Q.eval₂ (Int.castRingHom ℂ) z) := by
    have H : Metric.ball (0:ℂ) 1∈nhds a :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,dist_zero_right] using ha)
    filter_upwards [H] with z hz
    exact h z (by simpa [Metric.mem_ball,dist_zero_right] using hz)
  have K : AnalyticAt ℂ (fun z : ℂ=>1-z) a := analyticAt_const.sub analyticAt_id
  have B : AnalyticAt ℂ (fun z : ℂ=>∏ i,P i z) a :=
    Finset.analyticAt_fun_prod _ (fun i _=>an i)
  rw [←analyticOrderAt_congr he]
  change analyticOrderAt ((fun z=>1-z) * (fun z=>∏ i,P i z)) a=_
  rw [analyticOrderAt_mul K B,
    orderAt_finset_product P _ a (fun i _=>an i)]
  have k0 : analyticOrderAt (fun z : ℂ=>1-z) a=0 := by
    apply K.analyticOrderAt_eq_zero.mpr
    intro e
    have ea : a=1 := (sub_eq_zero.mp e).symm
    rw [ea,norm_one] at ha
    exact (lt_irrefl _) ha
  rw [k0,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact analyticOrderAt_comp_of_deriv_ne_zero (f:=F) (z₀:=a) (g:=fun z : ℂ=>z^(w i))
    (analyticAt_id.pow _) (by
      rw [deriv_pow_field]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (hw i).ne') (pow_ne_zero _ han))

#print axioms local_order_comp_power
#print axioms weighted_product_orders
end KiwiLean.P3a
