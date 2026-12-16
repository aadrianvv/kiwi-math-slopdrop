module

public import KiwiLean.R400.FixedCriticalContraction

@[expose] public section

/-!
# From the actual three-weight stationary sum to the unique simple zero

The exterior argument in FIXED-COUNTS.md §2 supplies a positive
three-weight balance and the strict norm bound for the orthocenter.
The algebraic identity H=−(s−S)/P follows from normalization and
one complex moment; the reciprocal moment is its conjugate on the
unit circle. This file connects the literal sums (3) to the precise
zero and derivative assertions established by contraction.
-/

namespace KiwiLean.R400.FixedCriticalWeightBridge

open Set Filter
open scoped ComplexConjugate Topology
open FixedCriticalLocalization FixedCriticalContraction
noncomputable section

def weightedH (m : UnitMarks) (aWeight bWeight cWeight : ℝ) (z : ℂ) : ℂ :=
  (aWeight : ℂ) / (m.a * (m.a-z)) + (bWeight : ℂ) / (m.b * (m.b-z)) +
    (cWeight : ℂ) / (m.c * (m.c-z))

def weightedQ (m : UnitMarks) (aWeight bWeight cWeight R : ℝ) (z : ℂ) : ℂ :=
  weightedH m aWeight bWeight cWeight z -
    ((R : ℂ)^4)⁻¹ * weightedH m aWeight bWeight cWeight (scaledArgument R z)

/-- Reciprocal moment is conjugate to the moment from disk automorphisms. -/
theorem reciprocal_balance (m : UnitMarks) {aWeight bWeight cWeight : ℝ}
    (balance : (aWeight : ℂ)*m.a + (bWeight : ℂ)*m.b + (cWeight : ℂ)*m.c = 0) :
    (aWeight : ℂ)/m.a + (bWeight : ℂ)/m.b + (cWeight : ℂ)/m.c = 0 := by
  have reciprocal {u : ℂ} (hu : ‖u‖ = 1) : u⁻¹ = conj u := by
    have unz : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
    apply mul_left_cancel₀ unz
    rw [mul_inv_cancel₀ unz, Complex.mul_conj, ← Complex.sq_norm, hu]
    norm_num
  have mirror := congrArg (starRingEnd ℂ) balance
  simpa only [map_add, map_mul, Complex.conj_ofReal, map_zero, div_eq_mul_inv,
    reciprocal m.normA, reciprocal m.normB, reciprocal m.normC] using mirror

private theorem weighted_partial (u v w z weight : ℂ) (unz : u ≠ 0)
    (zu : z-u ≠ 0) :
    (weight / (u * (u-z))) * ((z-u) * (z-v) * (z-w)) =
      -(weight/u) * ((z-v)*(z-w)) := by
  have uz : u-z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp zu).symm
  field_simp [unz, uz, zu]
  ring

theorem weightedH_eq (m : UnitMarks) {aWeight bWeight cWeight : ℝ}
    (normalized : aWeight+bWeight+cWeight = 1)
    (balance : (aWeight : ℂ)*m.a + (bWeight : ℂ)*m.b + (cWeight : ℂ)*m.c = 0)
    {z : ℂ} (noPole : m.cubic z ≠ 0) :
    weightedH m aWeight bWeight cWeight z = -(z-m.centerSum) / m.cubic z := by
  let S := m.centerSum
  let T := m.a*m.b + m.a*m.c + m.b*m.c
  let A := (aWeight : ℂ)
  let B := (bWeight : ℂ)
  let C := (cWeight : ℂ)
  have normal : A+B+C = 1 := by
    change (aWeight : ℂ) + (bWeight : ℂ) + (cWeight : ℂ) = 1
    exact_mod_cast normalized
  have invBal : A/m.a+B/m.b+C/m.c = 0 := reciprocal_balance m balance
  have an : m.a ≠ 0 := norm_pos_iff.mp (by rw [m.normA]; norm_num)
  have bn : m.b ≠ 0 := norm_pos_iff.mp (by rw [m.normB]; norm_num)
  have cn : m.c ≠ 0 := norm_pos_iff.mp (by rw [m.normC]; norm_num)
  have za : z-m.a ≠ 0 := fun eq => noPole (by simp [UnitMarks.cubic, eq])
  have zb : z-m.b ≠ 0 := fun eq => noPole (by simp [UnitMarks.cubic, eq])
  have zc : z-m.c ≠ 0 := fun eq => noPole (by simp [UnitMarks.cubic, eq])
  have pa := weighted_partial m.a m.b m.c z A an za
  have pb := weighted_partial m.b m.a m.c z B bn zb
  have pc := weighted_partial m.c m.a m.b z C cn zc
  have pb' : (B / (m.b*(m.b-z))) * m.cubic z = -(B/m.b)*((z-m.a)*(z-m.c)) := by
    rw [show m.cubic z = (z-m.b)*(z-m.a)*(z-m.c) by unfold UnitMarks.cubic; ring]
    exact pb
  have pc' : (C / (m.c*(m.c-z))) * m.cubic z = -(C/m.c)*((z-m.a)*(z-m.b)) := by
    rw [show m.cubic z = (z-m.c)*(z-m.a)*(z-m.b) by unfold UnitMarks.cubic; ring]
    exact pc
  let L := z^2 - S*z + T
  have split (weight u v : ℂ) (nz : u ≠ 0) (expanded : v = L + u*(z+u-S)) :
      (weight/u)*v = (weight/u)*L + weight*(z+u-S) := by
    rw [expanded, mul_add, ← mul_assoc, div_mul_cancel₀ _ nz]
  have sa := split A m.a ((z-m.b)*(z-m.c)) an (by dsimp [L, T, S, UnitMarks.centerSum]; ring)
  have sb := split B m.b ((z-m.a)*(z-m.c)) bn (by dsimp [L, T, S, UnitMarks.centerSum]; ring)
  have sc := split C m.c ((z-m.a)*(z-m.b)) cn (by dsimp [L, T, S, UnitMarks.centerSum]; ring)
  have moments : (A/m.a)*((z-m.b)*(z-m.c)) + (B/m.b)*((z-m.a)*(z-m.c)) +
      (C/m.c)*((z-m.a)*(z-m.b)) = z-S := by
    rw [sa, sb, sc]
    calc
      _ = (A/m.a+B/m.b+C/m.c)*L + (A+B+C)*(z-S) +
          (A*m.a+B*m.b+C*m.c) := by ring
      _ = _ := by rw [invBal, normal, balance, zero_mul, one_mul, zero_add, add_zero]
  apply (eq_div_iff noPole).2
  change (A / (m.a*(m.a-z)) + B / (m.b*(m.b-z)) + C / (m.c*(m.c-z))) * m.cubic z = -(z-S)
  rw [add_mul, add_mul, show (A / (m.a*(m.a-z))) * m.cubic z =
    -(A/m.a)*((z-m.b)*(z-m.c)) from pa, pb', pc']
  linear_combination -moments

theorem weightedQ_eq (m : UnitMarks) {aWeight bWeight cWeight : ℝ}
    (normalized : aWeight+bWeight+cWeight = 1)
    (balance : (aWeight : ℂ)*m.a + (bWeight : ℂ)*m.b + (cWeight : ℂ)*m.c = 0)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) (noPole : m.cubic z ≠ 0) :
    weightedQ m aWeight bWeight cWeight R z = stationarityQ m R z := by
  have near := norm_scale_le radius hz
  have scaledNZ := cubic_ne_zero_in_unit m (near.trans_lt (by norm_num : (1:ℝ)/39 < 1))
  rw [weightedQ, weightedH_eq m normalized balance noPole, weightedH_eq m normalized balance scaledNZ]
  rw [stationarityQ, epsilon]
  ring

theorem weightedQ_existsUnique_zero (m : UnitMarks) {aWeight bWeight cWeight : ℝ}
    (normalized : aWeight+bWeight+cWeight = 1)
    (balance : (aWeight : ℂ)*m.a + (bWeight : ℂ)*m.b + (cWeight : ℂ)*m.c = 0)
    (sumStrict : ‖m.centerSum‖ < 1) {R : ℝ} (radius : 39 ≤ R) :
    ∃! z : ℂ, ‖z‖ < R ∧ m.cubic z ≠ 0 ∧ weightedQ m aWeight bWeight cWeight R z = 0 := by
  obtain ⟨z, ⟨inside, noPole, zero⟩, uniq⟩ := stationarityQ_existsUnique_zero m sumStrict radius
  refine ⟨z, ⟨inside, noPole, ?_⟩, ?_⟩
  · rwa [weightedQ_eq m normalized balance radius inside.le noPole]
  · rintro y ⟨yr, yPole, yZero⟩
    exact uniq y ⟨yr, yPole, (weightedQ_eq m normalized balance radius yr.le yPole) ▸ yZero⟩

theorem weightedQ_localization_and_simple (m : UnitMarks) {aWeight bWeight cWeight : ℝ}
    (normalized : aWeight+bWeight+cWeight = 1)
    (balance : (aWeight : ℂ)*m.a + (bWeight : ℂ)*m.b + (cWeight : ℂ)*m.c = 0)
    (sumBound : ‖m.centerSum‖ ≤ 1) {R : ℝ} (radius : 39 ≤ R) {z : ℂ}
    (inside : ‖z‖ < R) (noPole : m.cubic z ≠ 0)
    (zero : weightedQ m aWeight bWeight cWeight R z = 0) :
    ‖z‖ < 2 ∧ z-m.centerSum = epsilon m R z * m.cubic z ∧ ‖epsilon m R z‖ < 1/1000000 ∧
      deriv (weightedQ m aWeight bWeight cWeight R) z ≠ 0 := by
  have equal := weightedQ_eq m normalized balance radius inside.le noPole
  have simpleZero : stationarityQ m R z = 0 := equal ▸ zero
  obtain ⟨near, identity, small⟩ := stationarity_localization m sumBound radius inside.le noPole simpleZero
  refine ⟨near, identity, small, ?_⟩
  have event : weightedQ m aWeight bWeight cWeight R =ᶠ[𝓝 z] stationarityQ m R := by
    have disk : ∀ᶠ w in 𝓝 z, ‖w‖ < R :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds inside
    filter_upwards [disk, (cubic_hasDerivAt m z).continuousAt.eventually_ne noPole] with w hw nz
    exact weightedQ_eq m normalized balance radius hw.le nz
  rw [event.deriv_eq]
  exact stationarityQ_deriv_ne_zero m sumBound radius inside.le noPole simpleZero

/-- Two positive active weights with zero first moment are exactly
equal on antipodal unit marks. The third weight is not present. -/
theorem two_weights_antipodal (m : UnitMarks) {aw bw : ℝ}
    (ap : 0 < aw) (bp : 0 < bw) (mass : aw+bw = 1)
    (balance : (aw : ℂ)*m.a + (bw : ℂ)*m.b = 0) :
    aw = 1/2 ∧ bw = 1/2 ∧ m.b = -m.a := by
  have relation : (aw : ℂ)*m.a = -((bw : ℂ)*m.b) := by linear_combination balance
  have nn := congrArg (fun z : ℂ => ‖z‖) relation
  simp only [norm_mul, norm_neg, m.normA, m.normB, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ap, abs_of_pos bp] at nn
  have ae : aw = 1/2 := by linarith
  have be : bw = 1/2 := by linarith
  refine ⟨ae, be, ?_⟩
  rw [ae, be] at balance
  have factor : ((1/2 : ℝ) : ℂ) * (m.a + m.b) = 0 := by rw [mul_add, balance]
  have origin : m.a + m.b = 0 := (mul_eq_zero.mp factor).resolve_left (by norm_num)
  linear_combination origin

private theorem antipodal_cubic_den_ne {u z : ℂ} (left : z ≠ u) (right : z ≠ -u) :
    u^2 - z^2 ≠ 0 := by
  rw [show u^2 - z^2 = (u-z)*(u+z) by ring]
  apply mul_ne_zero (sub_ne_zero.mpr left.symm)
  intro eq
  exact right (by linear_combination eq)

theorem weightedH_antipodal_eq (m : UnitMarks) (anti : m.b = -m.a) {z : ℂ}
    (left : z ≠ m.a) (right : z ≠ m.b) :
    weightedH m (1/2) (1/2) 0 z = 1/(m.a^2 - z^2) := by
  have unz : m.a ≠ 0 := norm_pos_iff.mp (by rw [m.normA]; norm_num)
  rw [anti] at right
  have root : m.a^2 - z^2 ≠ 0 := antipodal_cubic_den_ne left right
  have mNZ : m.a-z ≠ 0 := sub_ne_zero.mpr left.symm
  have pNZ : -(m.a)-z ≠ 0 := sub_ne_zero.mpr right.symm
  rw [weightedH, anti]
  push_cast
  simp only [zero_div, add_zero]
  field_simp [unz, mNZ, pNZ, root]
  ring

/-- The actual two-weight expression (3) never vanishes away from
the two marks. In contrast, the three-weight expression has one
simple zero under the acute-case orthocenter bound. -/
theorem weightedQ_two_positive_ne_zero (m : UnitMarks) {aw bw : ℝ}
    (ap : 0 < aw) (bp : 0 < bw) (mass : aw+bw = 1)
    (balance : (aw : ℂ)*m.a + (bw : ℂ)*m.b = 0)
    {R : ℝ} (radius : 39 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
    (left : z ≠ m.a) (right : z ≠ m.b) :
    weightedQ m aw bw 0 R z ≠ 0 := by
  obtain ⟨ae, be, anti⟩ := two_weights_antipodal m ap bp mass balance
  have unz : m.a ≠ 0 := norm_pos_iff.mp (by rw [m.normA]; norm_num)
  have rPos : 0 < R := by linarith
  have rNZ : (R : ℂ) ≠ 0 := by exact_mod_cast rPos.ne'
  have near := norm_scale_le radius hz
  have scaledA : scaledArgument R z ≠ m.a := by
    intro eq
    rw [eq, m.normA] at near
    norm_num at near
  have scaledB : scaledArgument R z ≠ m.b := by
    intro eq
    rw [eq, m.normB] at near
    norm_num at near
  have denominatorIdentity :
      ((R : ℂ)^4) * (m.a^2 - (scaledArgument R z)^2) = ((R : ℂ)^4)*m.a^2 - z^2 := by
    unfold scaledArgument
    field_simp [rNZ]
  have rescale : (((R : ℂ)^4)⁻¹) * (1/(m.a^2 - (scaledArgument R z)^2)) =
      1/(((R : ℂ)^4)*m.a^2 - z^2) := by
    rw [← denominatorIdentity]
    simp only [one_div, mul_inv]
  rw [ae, be, weightedQ, weightedH_antipodal_eq m anti left right,
    weightedH_antipodal_eq m anti scaledA scaledB, rescale]
  intro zero
  have inverseEq := sub_eq_zero.mp zero
  have denominatorEq : m.a^2 - z^2 = ((R : ℂ)^4)*m.a^2 - z^2 := by
    apply inv_injective
    simpa only [one_div] using inverseEq
  have product : (((R : ℂ)^4) - 1)*m.a^2 = 0 := by linear_combination -denominatorEq
  have eq4 : R^4 - 1 = 0 := by
    exact_mod_cast (mul_eq_zero.mp product).resolve_right (pow_ne_zero _ unz)
  have bound : (39:ℝ)^4 ≤ R^4 := pow_le_pow_left₀ (by norm_num) radius 4
  norm_num at bound
  linarith

private def realDot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private theorem unit_normSq {z : ℂ} (h : ‖z‖ = 1) : Complex.normSq z = 1 := by
  rw [← Complex.sq_norm, h]
  norm_num

private theorem dot_lt_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (distinct : u ≠ v) : realDot u v < 1 := by
  have first := unit_normSq hu
  have other := unit_normSq hv
  have positive := Complex.normSq_pos.mpr (sub_ne_zero.mpr distinct)
  rw [Complex.normSq_apply] at first other positive
  simp only [Complex.sub_re, Complex.sub_im] at positive
  unfold realDot
  nlinarith

private theorem weighted_pair_normSq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) :
    Complex.normSq ((a:ℂ)*u+(b:ℂ)*v) = a^2+b^2+2*a*b*realDot u v := by
  have first := unit_normSq hu
  have other := unit_normSq hv
  rw [Complex.normSq_apply] at first other ⊢
  simp only [realDot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination a^2*first + b^2*other

private theorem pair_balance {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {a b c : ℝ} (balanced : (a:ℂ)*u+(b:ℂ)*v = -((c:ℂ)*w)) :
    a^2+b^2+2*a*b*realDot u v = c^2 := by
  have eq := congrArg Complex.normSq balanced
  rw [weighted_pair_normSq hu hv, Complex.normSq_neg, Complex.normSq_mul, unit_normSq hw] at eq
  simpa [pow_two] using eq

/-- Orthocenter strictness from positive balanced weights and
distinct unit marks, with no triangle-angle formalism. The decisive
identity is (1−|S|²)abc=(b+c−a)(a+c−b)(a+b−c) for the weights. -/
theorem centerSum_lt_one_of_positive_balance (m : UnitMarks) {aw bw cw : ℝ}
    (ap : 0 < aw) (bp : 0 < bw) (cp : 0 < cw)
    (abNe : m.a ≠ m.b) (acNe : m.a ≠ m.c) (bcNe : m.b ≠ m.c)
    (balance : (aw : ℂ)*m.a + (bw : ℂ)*m.b + (cw : ℂ)*m.c = 0) :
    ‖m.centerSum‖ < 1 := by
  have ab := pair_balance m.normA m.normB m.normC
    (show (aw:ℂ)*m.a+(bw:ℂ)*m.b = -((cw:ℂ)*m.c) by linear_combination balance)
  have ac := pair_balance m.normA m.normC m.normB
    (show (aw:ℂ)*m.a+(cw:ℂ)*m.c = -((bw:ℂ)*m.b) by linear_combination balance)
  have bc := pair_balance m.normB m.normC m.normA
    (show (bw:ℂ)*m.b+(cw:ℂ)*m.c = -((aw:ℂ)*m.a) by linear_combination balance)
  have triangle {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
      (dotLess : d < 1) (squared : b^2+c^2+2*b*c*d = a^2) : a < b+c := by
    apply (sq_lt_sq₀ ha (add_nonneg hb.le hc.le)).mp
    nlinarith [mul_pos (mul_pos hb hc) (sub_pos.mpr dotLess)]
  have ta := triangle ap.le bp cp (dot_lt_one m.normB m.normC bcNe) bc
  have tb := triangle bp.le ap cp (dot_lt_one m.normA m.normC acNe) ac
  have tc := triangle cp.le ap bp (dot_lt_one m.normA m.normB abNe) ab
  have sumNorm : Complex.normSq m.centerSum =
      3+2*(realDot m.a m.b + realDot m.a m.c + realDot m.b m.c) := by
    have a1 := unit_normSq m.normA
    have b1 := unit_normSq m.normB
    have c1 := unit_normSq m.normC
    rw [Complex.normSq_apply] at a1 b1 c1 ⊢
    simp only [UnitMarks.centerSum, realDot, Complex.add_re, Complex.add_im]
    linear_combination a1+b1+c1
  have factored : aw*bw*cw*(1-‖m.centerSum‖^2) =
      (bw+cw-aw)*(aw+cw-bw)*(aw+bw-cw) := by
    rw [Complex.sq_norm, sumNorm]
    linear_combination -cw*ab - bw*ac - aw*bc
  have positive : 0 < aw*bw*cw*(1-‖m.centerSum‖^2) := by
    rw [factored]
    exact mul_pos (mul_pos (sub_pos.mpr ta) (sub_pos.mpr tb)) (sub_pos.mpr tc)
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  by_contra! large
  have bad : aw*bw*cw*(1-‖m.centerSum‖^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  linarith

/-- For three positive weights on distinct unit marks, the actual
stationarity expression has exactly one nonpole zero. It is simple
and satisfies all bounds in (4). The geometric assertion that a
minimizer supplies these weights and Q conditions remains external. -/
theorem weightedQ_three_positive (m : UnitMarks) {aw bw cw : ℝ}
    (ap : 0 < aw) (bp : 0 < bw) (cp : 0 < cw)
    (abNe : m.a ≠ m.b) (acNe : m.a ≠ m.c) (bcNe : m.b ≠ m.c)
    (normalized : aw+bw+cw = 1)
    (balance : (aw : ℂ)*m.a + (bw : ℂ)*m.b + (cw : ℂ)*m.c = 0)
    {R : ℝ} (radius : 39 ≤ R) :
    ∃! z : ℂ, ‖z‖ < R ∧ m.cubic z ≠ 0 ∧ weightedQ m aw bw cw R z = 0 ∧ ‖z‖ < 2 ∧
      z-m.centerSum = epsilon m R z * m.cubic z ∧ ‖epsilon m R z‖ < 1/1000000 ∧
      deriv (weightedQ m aw bw cw R) z ≠ 0 := by
  have strict := centerSum_lt_one_of_positive_balance m ap bp cp abNe acNe bcNe balance
  obtain ⟨z, ⟨inside, noPole, zero⟩, unique⟩ :=
    weightedQ_existsUnique_zero m normalized balance strict radius
  have centerData := weightedQ_localization_and_simple m normalized balance strict.le radius inside noPole zero
  refine ⟨z, ⟨inside, noPole, zero, centerData⟩, ?_⟩
  intro y hy
  exact unique y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end
end KiwiLean.R400.FixedCriticalWeightBridge
