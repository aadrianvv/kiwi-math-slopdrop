import KiwiLean.R404.VariableArmMismatch
import KiwiLean.R404.GuardZero

/-! A guarded mismatch only needs the direction of increasing bias.
The bound is uniform over the chosen squares inside a fixed guard. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set MeasureTheory Metric Filter GPSMarks GPSQuad PeriodicPlateau Pivotal KiwiLean.R398.Arm
open scoped Classical Topology

theorem guard_radius (g : TestPair) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (thickening r (side g.val.2 false)) (thickening r (side g.val.2 true)) ∧
    ∀ (R : ℝ) (rp : 0 < R) (u v : Bias), u ≤ v →
      mismatch g R rp u v ⊆ {m | crossed (region R (configuration v m)) g.val.2 ∧
        ¬almostCrossed (region R (configuration u m)) r g.val.2} := by
  obtain ⟨a,ap,ctl⟩ := GPSQuad.Robust.almost_controls g.property.2.2
  obtain ⟨b,bp,sep⟩ := side_radii g.val.2
  let r := min a b
  have ra : r ≤ a := min_le_left _ _
  have rb : r ≤ b := min_le_right _ _
  refine ⟨r,lt_min ap bp,sep.mono (thickening_mono rb _) (thickening_mono rb _),?_⟩
  intro R rp u v le m hit
  rcases hit with impossible|yes
  · have sub : region R (configuration u m) ⊆ region R (configuration v m) := by
      intro w hw
      obtain ⟨i,op,inside⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion₂.mpr ⟨i,monotone_configuration m le i op,inside⟩
    have low : crossed (region R (configuration u m)) g.val.1 :=
      GPSQuad.Robust.pull_crossing g.property.2.2 ((encode_exact R rp _ _).mp impossible.1)
    obtain ⟨K,hK,conn,inK,left,right⟩ := low
    exact (impossible.2 ((encode_exact R rp _ _).mpr
      ⟨K,hK,conn,inK.trans (inter_subset_inter Subset.rfl sub),left,right⟩)).elim
  refine ⟨(encode_exact R rp _ _).mp yes.1,?_⟩
  rintro ⟨K,hK,conn,inK,⟨x,hx,l⟩,y,hy,t⟩
  exact yes.2 ((encode_exact R rp _ _).mpr (ctl _ ⟨K,hK,conn,
    inK.trans (inter_subset_inter (thickening_mono ra _) Subset.rfl),
    ⟨x,hx,thickening_mono ra _ l⟩,y,hy,thickening_mono ra _ t⟩))

theorem guard_cost {R r A : ℝ} (rp : 0 < R) (pos : 0 < r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    (fine : (4/3:ℝ)/R < r) (u v : Bias) (uv : u ≤ v) (lo : unitInterval.symm v ≤ u)
    (A1 : 1 ≤ A) (prices : ∀ q : Bias, u ≤ q → q ≤ v → TagPrices q R A)
    {C : ℕ} (centers : Finset Site) (k : ℕ) (size : centers.card ≤ C) (kp : 1 ≤ k)
    (kr : (k:ℝ) ≤ R) (cover : ∀ i ∈ around rp Q, ¬tile R i ⊆ collar Q r → i ∈ armSquares centers k)
    (extract : ∀ i ∈ armSquares centers k, pivotal (tubeEvent R r Q) i ⊆ {ω | FourBox ω i k}) :
    markLaw.real {m | crossed (region R (configuration v m)) Q ∧
        ¬almostCrossed (region R (configuration u m)) r Q} ≤
      ((v:ℝ)-u) * (C * (variableArmCoeff A * R^(3/4:ℝ))) := by
  have bound (x : Site) : unitInterval.symm v ≤ edgeBias rp Q u v x ∧ edgeBias rp Q u v x ≤ v := by
    unfold edgeBias
    split
    · exact ⟨lo.trans uv,le_rfl⟩
    exact ⟨lo,uv⟩
  apply (protected_mismatch_le rp pos Q sep fine u v uv centers k cover).trans
  apply (variable_union_diff centers kp kr u v uv lo _ bound A1 prices (finite_tube_sites rp r Q)
    (tube_reads R r Q) (tube_inc R r Q) extract).trans
  have ap := variableArmCoeff_pos A1
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast size)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) kr (by norm_num)) ap.le)
    (by positivity) (by positivity)) (sub_nonneg.mpr uv)

private theorem clipped_pair {s R : ℝ} (pos : 0 < s) (small : s < 1/2) (big : 1 ≤ R) :
    (nearCriticalProbability (-s) R : ℝ) = 1/2 - s*R^(-(3/4:ℝ)) ∧
    (nearCriticalProbability s R : ℝ) = 1/2 + s*R^(-(3/4:ℝ)) := by
  have le : R^(-(3/4:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos big (by norm_num)
  have pay := mul_le_of_le_one_right pos.le le
  have rp := zero_lt_one.trans_le big
  have nonneg : 0 ≤ s * R^(-(3/4:ℝ)) := by positivity
  constructor
  · rw [nearCriticalProbability_eq,neg_mul,sub_eq_add_neg]
    exact ⟨by linarith,by linarith⟩
  exact nearCriticalProbability_eq ⟨by linarith,by linarith⟩

theorem moving_tags {M D K : ℝ} (env : CriticalEnvelope M D) (K1 : 1 ≤ K)
    (uniform : UniformFourBoxWindow 1 K) {s R : ℕ → ℝ} (pos : ∀ n, 0 < s n)
    (small : Tendsto s atTop (𝓝 0)) (big : Tendsto R atTop atTop) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ i in atTop,
      let u := nearCriticalProbability (-(s i)) (R i)
      let v := nearCriticalProbability (s i) (R i)
      u ≤ v ∧ unitInterval.symm v ≤ u ∧ ((v:ℝ)-u) * (R i)^(3/4:ℝ) = 2*s i ∧
      ∀ q : Bias, u ≤ q → q ≤ v → TagPrices q (R i) A := by
  let p i := nearCriticalProbability (s i) (R i)
  have late := small.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))
  have large := big.eventually (eventually_ge_atTop (1:ℝ))
  have scaled : Tendsto (fun i => |(p i:ℝ)-(critical:ℝ)| * (R i)^(3/4:ℝ)) atTop (𝓝 0) := by
    refine small.congr' ?_
    filter_upwards [late,large] with i si ri
    have rp := zero_lt_one.trans_le ri
    have pv := (clipped_pair (pos i) si ri).2
    have sp := pos i
    dsimp only [p]
    rw [pv,show (critical:ℝ) = 1/2 by rfl,add_sub_cancel_left,abs_of_pos (by positivity),
      Real.rpow_neg rp.le]
    field_simp
  obtain ⟨A,A1,law⟩ := eventual_tag_prices env K1 uniform
  refine ⟨A,A1,?_⟩
  filter_upwards [late,large,law R p big scaled] with i si ri price
  obtain ⟨low,high⟩ := clipped_pair (pos i) si ri
  have rp := zero_lt_one.trans_le ri
  have sp := pos i
  have nonneg : 0 ≤ s i * R i ^ (-(3/4:ℝ)) := by positivity
  let u := nearCriticalProbability (-(s i)) (R i)
  let v := p i
  have lo : (u:ℝ) = 1/2-s i*(R i)^(-(3/4:ℝ)) := low
  have hi : (v:ℝ) = 1/2+s i*(R i)^(-(3/4:ℝ)) := high
  refine ⟨show (u:ℝ) ≤ v by linarith only [lo,hi,nonneg],
    show 1-(v:ℝ) ≤ u by linarith only [lo,hi],?_,?_⟩
  · change ((v:ℝ)-u) * _ = _
    rw [lo,hi,Real.rpow_neg rp.le]
    field_simp
    ring
  intro q hq hq'
  apply price q
  change |(q:ℝ)-(critical:ℝ)| ≤ |(v:ℝ)-(critical:ℝ)|
  change (u:ℝ) ≤ q at hq
  change (q:ℝ) ≤ v at hq'
  rw [show (critical:ℝ) = 1/2 by rfl]
  exact abs_le.mpr ⟨by linarith only [le_abs_self ((v:ℝ)-1/2),lo,hi,hq],
    by linarith only [le_abs_self ((v:ℝ)-1/2),hq']⟩

#print axioms guard_cost
#print axioms moving_tags
end KiwiLean.R404.Triangular.GPSPlane
