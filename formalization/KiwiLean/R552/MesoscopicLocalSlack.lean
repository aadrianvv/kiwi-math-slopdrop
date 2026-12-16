import KiwiLean.R552.BlockVacancyNormalization
import KiwiLean.R552.GraphSlackStrict
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The mesoscopic derivative controls the truncated free graph

The slack only needs test slopes up to the largest actually observed
free degree, not all the way to d. The exact vacuum normalization of
the model block supplies the factor of τ/d in the derivative.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

private theorem telescoping_slope {D : ℕ} {a : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i < D, a ≤ h i - h (i+1)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ D) :
    ((t:ℝ)-(s:ℝ))*a ≤ h s-h t := by
  induction t with
  | zero =>
    have he : s = 0 := by omega
    subst s
    simp
  | succ t ih =>
    by_cases he : s = t+1
    · subst s; simp
    · have hst' : s ≤ t := by omega
      have hh := ih hst' (by omega)
      have hs' := hs t (by omega)
      push_cast
      linarith

private theorem square_slope {D u v : ℕ} {a : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i < D, a ≤ h i - h (i+1))
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ D+1) (hv' : v ≤ D+1) :
    a*((v:ℝ)-(u:ℝ))^2 ≤ ((v:ℝ)-(u:ℝ))*(h (u-1)-h (v-1)) := by
  have H (r s : ℕ) (hrs : r ≤ s) (hr : 1 ≤ r) (hs' : s ≤ D+1) :
      a*((s:ℝ)-(r:ℝ))^2 ≤ ((s:ℝ)-(r:ℝ))*(h (r-1)-h (s-1)) := by
    have hh := telescoping_slope hs (Nat.sub_le_sub_right hrs 1)
      (by omega : s-1 ≤ D)
    rw [Nat.cast_sub (hr.trans hrs),Nat.cast_sub hr,Nat.cast_one,sub_sub_sub_cancel_right] at hh
    have hrs' : (r:ℝ) ≤ s := by exact_mod_cast hrs
    have he := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hrs')
    convert he using 1
    ring
  rcases le_total u v with he | he
  · exact H u v he hu hv'
  · convert H v u he hv hu' using 1 <;> ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem graphSlack_ge_square_triangles_bounded {D : ℕ} (M : Finset (Sym2 V))
    (hdeg : ∀ u, freeDegree G M u ≤ D+1) {a : ℝ} {h : ℕ → ℝ} (hs : ∀ i < D, a ≤ h i-h (i+1)) :
    a*(freeDegreeSquare G M + orderedFreeTriangles G M) ≤ graphSlack G M h := by
  unfold graphSlack
  rw [mul_add,add_comm]
  apply add_le_add
  · unfold orderedFreeTriangles wedgeCorrection
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
      Finset.sum_le_sum fun w hw => ?_
    by_cases huw : G.Adj u w
    · simp only [huw,ite_true,mul_one]
      have hw' : w ∈ freeNeighbors G M u := (mem_freeNeighbors G).mpr
        ⟨((mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)).1,huw⟩
      have hn := ((mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)).2.ne
      have hu : 2 ≤ freeDegree G M u := by
        have hsub : ({v,w} : Finset V) ⊆ freeNeighbors G M u := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hv
          · rw [Finset.mem_singleton.mp hz]
            exact hw'
        simpa [freeDegree,hn] using Finset.card_le_card hsub
      have hb := hdeg u
      have he := hs (freeDegree G M u-2) (by omega)
      rwa [show freeDegree G M u-2+1 = freeDegree G M u-1 by omega] at he
    · simp [huw]
  · unfold degreeCorrection freeDegreeSquare freeEdgeSum
    rw [← mul_assoc, mul_comm a, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
    have hvu : u ∈ freeNeighbors G M v :=
      (mem_freeNeighbors G).mpr ⟨hu,((mem_freeNeighbors G).mp hv).2.symm⟩
    exact square_slope hs (Finset.card_pos.mpr ⟨v,hv⟩) (Finset.card_pos.mpr ⟨u,hvu⟩)
      (hdeg u) (hdeg v)

def goodFreeDegrees (τ : ℝ) (M : Finset (Sym2 V)) : Prop :=
  ∀ u : V, (freeDegree G M u : ℝ) ≤ 8*τ

def degreeTriangleObservable (M : Finset (Sym2 V)) : ℝ :=
  freeDegreeSquare G M + orderedFreeTriangles G M

def truncatedDegreeTriangle (τ : ℝ) (M : Finset (Sym2 V)) : ℝ :=
  if goodFreeDegrees G τ M then degreeTriangleObservable G M else 0

theorem degreeTriangleObservable_nonneg (M : Finset (Sym2 V)) :
    0 ≤ degreeTriangleObservable G M := by
  unfold degreeTriangleObservable freeDegreeSquare orderedFreeTriangles freeEdgeSum
  apply add_nonneg
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun v _ => sq_nonneg _)
  · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      Finset.sum_nonneg fun w _ => by split <;> norm_num

theorem truncatedDegreeTriangle_nonneg (τ : ℝ) (M : Finset (Sym2 V)) :
    0 ≤ truncatedDegreeTriangle G τ M := by
  unfold truncatedDegreeTriangle
  split
  · exact degreeTriangleObservable_nonneg G M
  · exact le_rfl

theorem mesoscopic_slope_constant {d x τ : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hτ : 0 < τ) (hm : x*τ^2 = d) (hxτ : 1 ≤ x*τ) {i : ℕ} (hi : (i:ℝ) ≤ 8*τ) :
    1/(1800*d) ≤ x/(18*(testScale x τ i)^2) := by
  have hB : 0 < testScale x τ i := by unfold testScale; positivity
  have hC : testScale x τ i ≤ 10*x*τ := by
    have H := mul_le_mul_of_nonneg_left hi hx.le
    unfold testScale
    linarith only [H,hxτ]
  have hs : (testScale x τ i)^2 ≤ 100*x*d := calc
    _ ≤ (10*x*τ)^2 := pow_le_pow_left₀ hB.le hC 2
    _ = 100*x*(x*τ^2) := by ring
    _ = _ := by rw [hm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hs]

/-- The nonasymptotic lower bound before re-inserting the discarded
high-degree event. The x and τ hypotheses are eventually automatic on
the manuscript's mesoscopic activity band. -/
theorem mesoscopic_derivative_truncated {q D : ℕ} (hq : 0 < q)
    (hn : Fintype.card V = 2*q*(D+1)) (hreg : G.IsRegularOfDegree (D+1))
    {x τ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hτ : 0 < τ) (hτU : τ/((D:ℝ)+1) ≤ 1/4) (hm : x*τ^2 = ((D:ℝ)+1)) :
    (1/(7200*τ^3)) * gibbsMean G x (truncatedDegreeTriangle G τ) ≤
      x*deriv (logDiscrepancy G q (D+1)) x := by
  let d : ℝ := ((D:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hτU' : τ/d ≤ 1/4 := hτU
  have hm' : x*τ^2 = d := hm
  have hX : 1 ≤ x*τ := by
    have he : x*τ*(τ/d) = 1 := by rw [← mul_div_assoc,show x*τ*τ = d by rw [← hm']; ring]; exact div_self hd.ne'
    have h := mul_le_mul_of_nonneg_left (show τ/d ≤ 1 by linarith only [hτU'])
      (mul_nonneg hx.le hτ.le)
    linarith only [h,he]
  have hscale : x*d ≤ (1+x*τ)^2 := calc
    _ = (x*τ)^2 := by rw [← hm']; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 2
  obtain ⟨h,hh,hh0,hs,he⟩ := exists_mesoscopicTest D hx (by linarith only [hxU]) hτ.le hscale
  let c : ℝ := d*h 0
  have hc : 0 ≤ c := by
    have H := hh0 0 (Nat.zero_le _)
    have Hp : 0 ≤ (3*testScale x τ 0)⁻¹ := by unfold testScale; positivity
    exact mul_nonneg hd.le (Hp.trans H)
  have hE (r : ℕ) (hr : r ≤ D+1) : leftTest (D+1) h r - x*rightTest h r = c-r := by
    simpa only [Nat.cast_add,Nat.cast_one,c,d] using he r hr
  have hDer := discrepancy_derivative_of_test G hn hreg hx h hc hE
  have hden := reference_test_denominator_le hq (Nat.zero_lt_succ D) hx hxU hτ
    (by simpa only [Nat.cast_succ] using hτU)
    (by simpa only [Nat.cast_succ] using hm) h hc hE
  let a : ℝ := 1/(1800*d)
  have hM : a*gibbsMean G x (truncatedDegreeTriangle G τ) ≤
      gibbsMean G x (fun M => graphSlack G M h) := by
    rw [← gibbsMean_const_mul]
    refine gibbsMean_mono G hx.le (f := fun M => a*truncatedDegreeTriangle G τ M)
      (g := fun M => graphSlack G M h) fun M => ?_
    unfold truncatedDegreeTriangle
    by_cases hGood : goodFreeDegrees G τ M.1
    · simp only [hGood,ite_true]
      let L := min D ⌊8*τ⌋₊
      have hb (u : V) : freeDegree G M.1 u ≤ L+1 := by
        have h₁ := (freeDegree_le G M.1 u).trans_eq (hreg.degree_eq u)
        have h₂ : freeDegree G M.1 u ≤ ⌊8*τ⌋₊ := Nat.le_floor (hGood u)
        dsimp [L]
        omega
      apply graphSlack_ge_square_triangles_bounded G M.1 hb
      intro i hi
      have hiD : i < D := hi.trans_le (min_le_left _ _)
      have hiτ : (i:ℝ) ≤ 8*τ := by
        have hF : i ≤ ⌊8*τ⌋₊ := hi.le.trans (min_le_right _ _)
        exact (by exact_mod_cast hF : (i:ℝ) ≤ ⌊8*τ⌋₊).trans (Nat.floor_le (by positivity))
      exact (mesoscopic_slope_constant hd hx hτ hm' hX hiτ).trans (hs _ hiD)
    · simpa only [hGood,ite_false,mul_zero] using graphSlack_nonneg G (M := M.1) hh
  have hC : 0 ≤ gibbsMean G x (truncatedDegreeTriangle G τ) :=
    gibbsMean_nonneg G hx.le fun M => truncatedDegreeTriangle_nonneg G τ M.1
  have hCoef : 1/(7200*τ^3) ≤ (x^2/(2*(1+x*c)))*a := by
    have hden' : 1+x*c ≤ 2*d/τ := by
      simpa only [Nat.cast_succ,d] using hden
    have hLe : 2*(1+x*c) ≤ 4*d/τ := calc
      _ ≤ 2*(2*d/τ) := mul_le_mul_of_nonneg_left hden' (by norm_num)
      _ = _ := by ring
    have hLo : x^2/(4*d/τ) ≤ x^2/(2*(1+x*c)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hLe
    calc
      _ = (x*τ^2)^2/(7200*d^2*τ^3) := by rw [hm']; field_simp [hd.ne',hτ.ne']
      _ = x^2/(4*d/τ)*a := by dsimp [a]; field_simp [hd.ne',hτ.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLo (by dsimp [a]; positivity)
  rw [hDer]
  calc
    _ ≤ (x^2/(2*(1+x*c))*a)*gibbsMean G x (truncatedDegreeTriangle G τ) :=
      mul_le_mul_of_nonneg_right hCoef hC
    _ = (x^2/(2*(1+x*c)))*(a*gibbsMean G x (truncatedDegreeTriangle G τ)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

#print axioms mesoscopic_derivative_truncated

end KiwiLean.R552
