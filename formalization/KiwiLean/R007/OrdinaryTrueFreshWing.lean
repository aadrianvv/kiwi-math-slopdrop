import KiwiLean.R007.OrdinaryFreshSingleton
import KiwiLean.R007.OrdinaryUnifiedWingPrice
/-! Bind the independently generated true first geometric to the
same all-integer weighted-sum scale as all other packets. The
survival sheet may already be conditioned on any countable wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem permanent_singleton_true_wing {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    [IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{ι B:Type}[Countable ι][Fintype B]{L n:ℕ}(_l:L=1)(_n:n=1)(np:0<n)
    (h:ℕ→ℝ)(_h:h=fun _=>1)(gain:Fin n→ℝ)(_g:gain=fun _=>0)(a:ℕ→ℝ)(ap:∀i,0<a i)(_cap:a 0≤1)
    {T:ℝ}(t k:ι→ℝ)(_time:1≤T)(_finish:log 2≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤k i)(b:B)(e:Bool),
    let U:Measure unitInterval:=volume
    let A:={z:Ω|∀i,J (interior T (t i)) z≤k i}
    let Q:=(((P.restrict A).prod P).prod P).prod (Measure.pi fun _:B=>U.prod U)
    let X:=((Ω×Ω)×Ω)×(B→unitInterval×unitInterval)
    let w:=fun (z:Ω)(i:Fin n)=>J (logDyadicLoad L i.val h) z
    let g:=fun z:X=>wingSide e (realWingChannels gain ((w z.1.1.1,w z.1.1.2),w z.1.2))
    let x:=fun z:X=>freshExpVector n (wingSide e (z.2 b))
    let err:=fun d (z:X)=>∑i∈range n,rowWeight d L i*
       observedError a ap (fun i=>rounded (a i.val) (x z i)) (g z) i
    let H:=fun z:X=>freshCellBudget (x z ⟨0,np⟩,g z ⟨0,np⟩)
    (∀ᵐz ∂Q,∀d:ℕ,abs (err d z)≤min 1 ((d:ℝ)/L)*H z) ∧
    ∀y:ℝ,0<y→Q.real {z|y≤H z}≤P.real A*C*sqrt (1*(physicalPacketScale n)^(2*p)/y^(2*p)):=by
  obtain ⟨C,c0,S⟩:=realised_fresh_singleton law
  let G:=unitExp.prod (gaussianReal 0 (windowVars (fun _=>1) (fun _=>zero_lt_one) 0))
  let K:=∫w,freshCellBudget w^(2*p) ∂G
  have K0:0≤K:=integral_nonneg (fun z=>pow_nonneg (by unfold freshCellBudget;positivity) _)
  refine ⟨C*sqrt K,mul_nonneg c0 (sqrt_nonneg _),?_⟩
  intro ι B _ _ L n l n₁ np h h₁ gain g₁ a ap cap T t k time finish times levels b e
  subst L;subst n;subst h;subst gain
  intro U A Q X w g x err H
  have R:=S t k time finish times levels b e (2*p) (by omega)
  constructor
  · filter_upwards [R.1] with z hz d
    have single:=hz (a 0) (ap 0) cap
    dsimp only [err]
    simp only [Finset.sum_range_one,observedError,Nat.zero_lt_succ,dif_pos,rowWeight,
      Nat.add_zero,Nat.cast_one,div_one,abs_mul,abs_of_nonneg (le_min zero_le_one (Nat.cast_nonneg d))]
    exact mul_le_mul_of_nonneg_left single (le_min zero_le_one (Nat.cast_nonneg _))
  · exact uniform_singleton_wing_tail Q H p measureReal_nonneg c0 K0 R.2

#print axioms permanent_singleton_true_wing
end KiwiLean.R007.BlockApprox
