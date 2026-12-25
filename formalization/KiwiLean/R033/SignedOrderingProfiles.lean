import KiwiLean.R033.MeshPrimitive
import KiwiLean.R033.PhysicalOrderDefs
import KiwiLean.R033.TwoPulseScalarBound
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem physical_two_order_profiles (F:FBM (1/2)) {n:ℕ}(hn:0<n)(z:SignBlock F n)
    (match0:fullPrimitiveMatch F n z)(b:Bool){r R J:ℝ}(cut:2*(n:ℝ)<r)
    (cap:r≤2*(n:ℝ)+2*(n:ℝ))(R0:0<R)(upper:2*(n:ℝ)≤R)(rev:R≤J-r)(t:ℝ):
    let q:=2*(n:ℝ)
    |physicalAtomRead F n z b false q r J t - brownianPulse F cut.le t (if b then z.1.2 else z.1.1)|≤
       sqrt 2*physicalErrorMark F n R z*blockProfile (log q) t ∧
    |physicalAtomRead F n z b true q r J t|≤
       2*sqrt 2*physicalErrorMark F n R z*blockProfile (log R) t:=by
  let q:=2*(n:ℝ)
  let x:=signPosition n q
  let u:=signLetter n (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) (if b then -1 else 1)
  let w:=if b then z.1.2 else z.1.1
  let H:=pairHeight F q z
  let D:=physicalMark F n z
  have qp:0<q:=by dsimp only [q];positivity
  have h0:0≤H:=add_nonneg (blockHeight_nonneg _ _ _) (blockHeight_nonneg _ _ _)
  have d0:0≤D:=sqrt_nonneg _
  have K:sqrt q*D=sqrt (signBlockPrice F n z):=physicalMark_times_root F hn z
  have evH:blockHeight F q w≤H:=by
    cases b with
    | false=>exact le_add_of_nonneg_right (blockHeight_nonneg _ _ _)
    | true=>exact le_add_of_nonneg_left (blockHeight_nonneg _ _ _)
  have he:‖F.block q w‖≤sqrt q*H:=by
    have e:sqrt q*blockHeight F q w=‖F.block q w‖:=by unfold blockHeight;field_simp
    rw [←e];exact mul_le_mul_of_nonneg_left evH (sqrt_nonneg _)
  have lo(j:Fin n⊕Fin n):q≤x j:=by
    cases j with
    | inl j=>change q≤q+2*(j.val:ℝ);linarith only [Nat.cast_nonneg (α:=ℝ) j.val]
    | inr j=>change q≤q+2*(j.val:ℝ)+1;linarith only [Nat.cast_nonneg (α:=ℝ) j.val]
  have bridge(closed:Bool)(y:ℝ)(hy:y∈Icc q r):
      |(∑i,jumpRead closed (x i) (u i) y)-F.B (y-q) w|≤sqrt (signBlockPrice F n z):=
    match0 q b closed y ⟨hy.1,hy.2.trans cap⟩
  exact two_pulse_scalar_bound F w x u qp cut cap R0 upper rev d0 h0 lo he
    (by intro c y hy;rw [K];exact bridge c y hy) t
#print axioms physical_two_order_profiles
end KiwiLean.R033
