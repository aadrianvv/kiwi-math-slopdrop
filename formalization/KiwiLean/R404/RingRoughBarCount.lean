import KiwiLean.R404.RingRoughBarCenters

/-! After fixing a coarse approximation, the number of
squares at the refined spacing is at most quadratic. The price
of escaping through any vertical channel vanishes exponentially. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

theorem span {a b : ℤ} (le : a ≤ b) {m : ℕ} (mp : 0 < m) :
    (Finset.Icc (a*m) (b*m)).card ≤ (Finset.Icc a b).card * m := by
  have sm := mul_le_mul_of_nonneg_right le (Int.natCast_nonneg m)
  suffices q : ((Finset.Icc (a*m) (b*m)).card:ℤ) ≤ (Finset.Icc a b).card * (m:ℤ) by exact_mod_cast q
  rw [Int.card_Icc_of_le (a:=a*m) (b:=b*m) (by omega),
    Int.card_Icc_of_le (a:=a) (b:=b) (by omega)]
  have p : (1:ℤ) ≤ m := by omega
  linarith

theorem count {P : Rect} (a : Active P) {m : ℕ} (mp : 0 < m) :
    (centers (stretch P m)).card ≤ (centers P).card * m^2 := by
  simp only [stretch,centers,Finset.card_product]
  exact (Nat.mul_le_mul (span a.1 mp) (span a.2 mp)).trans_eq (by ring)

theorem low {P : Rect} (a : Active P) (M : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ((centers (stretch P (M*m))).card:ℝ) * (2*(1/2:ℝ)^m) ≤ ε := by
  let c := ((centers (stretch P M)).card:ℝ)
  have lim : Tendsto (fun m : ℕ => (2*c)*((m:ℝ)^2*(1/2:ℝ)^m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*c)
  filter_upwards [lim.eventually (gt_mem_nhds ep),eventually_gt_atTop 0] with m good mp
  rw [← twice]
  have k : ((centers (stretch (stretch P M) m)).card:ℝ) ≤ c*(m:ℝ)^2 := by
    unfold c
    exact_mod_cast count (a.at_scale M) mp
  exact (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2*(1/2:ℝ)^m)).trans
    ((show _ = (2*c)*((m:ℝ)^2*(1/2:ℝ)^m) by ring).trans_le good.le)

#print axioms low

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
