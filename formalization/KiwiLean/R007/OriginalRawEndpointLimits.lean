import KiwiLean.R007.RawMarkedRateAlgebra
import KiwiLean.R007.RawPinnedRectangle
import KiwiLean.R007.RawMarkedCapEstimate
import KiwiLean.R007.MarkedPinSequence
import KiwiLean.R007.SoftScaleBounds
/-! The two genuine finite-sheet raw endpoint tests have rank-one asymptotics under
the full soft survival condition. Inputs are explicitly the two semigroup conclusions
at the very same rate (discharged in ActualRawEndpointLimits). No infinite determinant
or weak-to-conditional argument is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

def RawEndpointLimits {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (θ:ℝ):Prop:=
    ∀{R D η:ℝ},0≤D→0<η→∀ {α β:Type} [Countable α] [Countable β]
    (u:α→Gaussian.Driving) (v:β→Gaussian.Driving),
    (∀ i,u i∈(Submodule.span ℝ (compactCells 0 R)).topologicalClosure)→
    (∀ j,v j∈(Submodule.span ℝ (compactCells 0 R)).topologicalClosure)→
    (∀i,sheetSupported (Ioc 0 R) (u i))→(∀j,sheetSupported (Ioc 0 R) (v j))→
    ∀{A:Set (α→ℝ)} {B:Set (β→ℝ)},MeasurableSet A→MeasurableSet B→
    ∃ k:Bool→Bool→ℝ,(∀i j,Tendsto (fun T=>exp (θ*T)*
      P.real (rawMarkedSoft J T R D η u v (optionalRaw i A) (optionalRaw j B))) atTop (𝓝 (k i j)))
       ∧ k true true*k false false=k true false*k false true

theorem raw_endpoint_limits_from_semigroup {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P} (law:∀ y,HasLaw ⇑(J y) (gaussianReal 0 (‖y‖₊^2)) P)
    {θ C:ℝ} (cp:0<C) (hard:Tendsto (fun t=>exp (θ*t)*P.real {w|∀q:ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C))
    (lim:HasSoftRectangleLimits P J θ):RawEndpointLimits J θ:=by
  intro R D η D0 η0 α β _ _ u v hu hv su sv A B ma mb
  let m:=⌈R⌉₊
  let n:=fun j:ℕ=>j+m
  let L:=fun j:ℕ=>(n j:ℝ)
  let e:=markPinSize
  let p:=fun j=>independentPinMass 0 (e j)
  let z:=fun i j t=>P.real (rawMarkedSoft J t R D η u v (optionalRaw i A) (optionalRaw j B))
  let a:=fun j s=>cappedMass P J (n j) s D η
  let b:=fun i j h s=>P.real (rawPinCap J R (L h) s D η (e h) u v (optionalRaw i A) (optionalRaw j B))
  have L0(j):0≤L j:=Nat.cast_nonneg _
  have RL(j):R≤L j:=by
    change R≤((j+m:ℕ):ℝ)
    exact (Nat.le_ceil R).trans (Nat.cast_le.mpr (show ⌈R⌉₊≤j+m from Nat.le_add_left m j))
  obtain ⟨M,UM⟩:=soft_scale_bounds law D0 η0 cp hard
  obtain ⟨_,_,cap⟩:=soft_vs_caps law η0
  obtain ⟨c,d,c0,d0,E⟩:=raw_marked_cap_estimate law η0
  have Pp(j):0<p j:=independentPinMass_pos (mark_pin_size j).1
  obtain ⟨rp,r0⟩:=mark_error_price m c0 d0 D0 η0
  have AU(j):∀ᶠ T:ℝ in atTop,exp (θ*T)*a j (T-2*L j)≤M:=by
    filter_upwards [UM,eventually_ge_atTop (2*L j),eventually_ge_atTop (1:ℝ)] with T U eT t1
    have eq:L j+(T-2*L j)+L j=T:=by ring
    have sz:1≤(n j:ℝ)+(T-2*L j)+n j:=eq.symm ▸ t1
    have H: a j (T-2*L j)≤softMass P J T D η:=by
      have N:=(cap D0 (sub_nonneg.mpr eT) (n j) sz).1
      rwa [show ((n j:ℝ)+(T-2*L j)+n j)=T from eq] at N
    exact (mul_le_mul_of_nonneg_left H (exp_pos _).le).trans U.2
  apply raw_marked_rate_algebra (z:=z) (a:=a) (b:=b) (L:=L) (p:=p) (M:=M)
    (r:=fun j=>markError j m c d D η) (fun _ _ _ _=>ENNReal.toReal_nonneg) Pp rp r0 AU
  · intro j
    exact pinned_raw_rectangles J lim (L0 j) (RL j) u v hu hv ma mb D η (e j)
  · intro i j h
    filter_upwards [eventually_ge_atTop (2*L h),eventually_ge_atTop (1:ℝ)] with T eT t1
    have eq:L h+(T-2*L h)+L h=T:=by ring
    have sz:1≤(n h:ℝ)+(T-2*L h)+n h:=eq.symm ▸ t1
    have X:=E D0 (sub_nonneg.mpr eT) (mark_pin_size h).1 (mark_pin_size h).2 (n h) (RL h) sz
      u v su sv (optionalRaw i A) (optionalRaw j B) (optional_raw_meas ma i) (optional_raw_meas mb j)
    dsimp only at X
    rw [show (n h:ℝ)+(T-2*L h)+n h=T from eq] at X
    exact X
end KiwiLean.R007.Gaussian
