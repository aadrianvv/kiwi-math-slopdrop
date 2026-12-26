import KiwiLean.R404.RingRoughFreePerturb

/-! For a slowly decreasing sequence it suffices to approximate
on multiples of a fixed integer that can depend on the accuracy.
Apply the result to event prices in the same critical field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {f : ℕ → ℝ} {E : Signal}

theorem Slow.sparse (h : Slow f) (approx : ∀ ε : ℝ, 0 < ε →
    ∃ (K : ℕ) (g : ℕ → ℝ) (v : ℝ), 0 < K ∧ Tendsto g atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, |f (K*n)-g n| ≤ ε) : ∃ v, Tendsto f atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε ep
  have pos : 0 < ε/7 := by positivity
  obtain ⟨K,g,v,kp,lim,ok⟩ := approx _ pos
  obtain ⟨N,high⟩ := eventually_atTop.mp (ok.and (Metric.tendsto_nhds.mp lim _ pos))
  obtain ⟨A,step⟩ := h _ pos
  have near (n) (hn : N ≤ n) : v-2*(ε/7) ≤ f (K*n) ∧ f (K*n) ≤ v+2*(ε/7) := by
    obtain ⟨a,b⟩ := high n hn
    rw [Real.dist_eq,abs_lt] at b
    rw [abs_le] at a
    constructor <;> linarith
  have both (n) (hn : (N+A)*K ≤ n) : v-3*(ε/7) ≤ f n ∧ f n ≤ v+3*(ε/7) := by
    let m := n/K
    have low : N+A ≤ m := (Nat.le_div_iff_mul_le kp).mpr hn
    have sm : K*m ≤ n := Nat.mul_div_le _ _
    have far : n < K*(m+1) := by
      rw [mul_add,mul_one]
      have := Nat.mod_add_div n K
      have := Nat.mod_lt n kp
      unfold m
      omega
    have a : K*A ≤ K*m := Nat.mul_le_mul_left K (by omega)
    have b := (Nat.le_mul_of_pos_left A kp).trans a
    have e : n-K*m ≤ K := by rw [mul_add,mul_one] at far;omega
    have p := step _ b _ ((Nat.mul_le_mul_right A e).trans a)
    rw [Nat.add_sub_of_le sm] at p
    have d : K*(m+1)-n ≤ K := by rw [mul_add,mul_one];omega
    have q := step n (by omega) _ ((Nat.mul_le_mul_right A d).trans (a.trans sm))
    rw [Nat.add_sub_of_le far.le] at q
    exact ⟨by linarith [(near m (by omega)).1],by linarith [(near (m+1) (by omega)).2]⟩
  refine ⟨(N+A)*K,?_⟩
  intro i hi j hj
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [both i hi,both j hj]

theorem mass_errors (A B : Set Config) : |mass A-mass B| ≤ mass (errors A B) := by
  have f : A ⊆ B ∪ errors A B := by unfold errors;tauto_set
  have g : B ⊆ A ∪ errors A B := by unfold errors;tauto_set
  have x := (measureReal_mono (μ:=siteLaw critical) f).trans (measureReal_union_le ..)
  have y := (measureReal_mono (μ:=siteLaw critical) g).trans (measureReal_union_le ..)
  unfold mass
  rw [abs_le]
  constructor <;> linarith

#print axioms Slow.sparse

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
