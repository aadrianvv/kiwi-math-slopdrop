import KiwiLean.R007.ExactOrdinaryToRankedOrder
/-! An ordinary lower floor alone implies a literal sharp fixed-size
lower floor. The upper and any leading coefficient are unnecessary.
The conditional two-adjacent-atom price remains genuine throughout. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

def PositiveFloor (f:ℕ→ℝ):Prop:=∃l:ℝ,0<l ∧ ∀ᶠ n in atTop,l≤f n
theorem floor_congr {f g:ℕ→ℝ}(h:PositiveFloor f)(eq:f=ᶠ[atTop]g):PositiveFloor g:=by
  obtain ⟨l,lp,B⟩:=h;exact ⟨l,lp,B.mp (eq.mono fun _ e H=>e ▸ H)⟩
theorem floor_mul_poslimit {f g:ℕ→ℝ}{c:ℝ}(h:PositiveFloor f)(cp:0<c)(L:Tendsto g atTop (𝓝 c)):
    PositiveFloor (fun n=>f n*g n):=by
  obtain ⟨l,lp,B⟩:=h
  refine ⟨l*(c/2),by positivity,?_⟩
  filter_upwards [B,L.eventually (Ioi_mem_nhds (show c/2<c by linarith))] with n b q
  exact mul_le_mul b (le_of_lt q) (by positivity) (lp.le.trans b)

theorem side_relative_floor {θ ε l:ℝ}(half:ε≤b/2)
    (bounds:∀ᶠ n in atTop,∀d∈innerBand ε n,l≤(temperature n)^θ*trueSign n d):
    ∀ᶠ n in atTop,l*relativeMixture ε n≤pooledScale θ n*twoMarked (originalTilt n) n (innerBand ε n):=by
  classical
  obtain ⟨A,_,cap⟩:=conditionalRatio_cap half
  filter_upwards [bounds,cap] with n hn cn
  let W:=fun d:ℕ=>(sideLaw (originalTilt n)).real {d}
  let Z:=fun d:ℕ=>W d*conditionalRatio ε n d
  let V:=fun d:ℕ=>W d*((innerBand ε n).indicator (rawPair n) d)
  have sw:Summable W:=by simp only[W,sideLaw_atom];exact (sideWeight_summable _).div_const _
  have wn(d:ℕ):0≤W d:=measureReal_nonneg
  have sz:Summable Z:=Summable.of_nonneg_of_le (fun d=>mul_nonneg (wn d) (conditionalRatio_nonneg ..))
     (fun d=>mul_le_mul_of_nonneg_left (cn d) (wn d)) (sw.mul_right A)
  have vb(d:ℕ):0≤V d ∧ V d≤W d*2:=by
    by_cases h:d∈innerBand ε n
    · simp only[V,indicator_of_mem h];constructor
      · exact mul_nonneg (wn d) (rawPair_nonneg ..)
      · apply mul_le_mul_of_nonneg_left _ (wn d)
        have U:jointAtom (temperature_pos n) d n≤1:=measureReal_le_one
        have T:jointAtom (temperature_pos n) d (n+1)≤1:=measureReal_le_one
        unfold rawPair;linarith
    · simp only[V,indicator_of_notMem h,mul_zero];exact ⟨le_rfl,mul_nonneg (wn d) (by norm_num)⟩
  have sv:Summable V:=Summable.of_nonneg_of_le (fun d=>(vb d).1) (fun d=>(vb d).2) (sw.mul_right 2)
  have lift(d:ℕ):l*Z d≤pooledScale θ n*V d:=by
    by_cases h:d∈innerBand ε n
    · have eq:pooledScale θ n*V d=((temperature n)^θ*trueSign n d)*Z d:=by
        dsimp only [V,Z,pooledScale,conditionalRatio];simp only [indicator_of_mem h]
        field_simp [(trueSign_pos n d).ne']
      rw [eq];exact mul_le_mul_of_nonneg_right (hn d h) (mul_nonneg (wn d) (conditionalRatio_nonneg ..))
    · simp [Z,V,conditionalRatio,indicator_of_notMem h]
  have e:pooledScale θ n*twoMarked (originalTilt n) n (innerBand ε n)=∑'d,pooledScale θ n*V d:=by
    rw [originalTilt,two_marked_exact (temperature_pos n),tsum_mul_left];rfl
  change l*(∑'d,Z d)≤_
  rw [e,←tsum_mul_left]
  exact (sz.mul_left l).tsum_le_tsum lift (sv.mul_left _)

theorem pooled_floor_from_side {θ ε l:ℝ}(ep:0<ε)(half:ε≤b/2)(lp:0<l)
    (bounds:∀ᶠ n in atTop,∀d∈innerBand ε n,l≤(temperature n)^θ*trueSign n d):
    PositiveFloor (fun n=>pooledScale θ n*twoAll (originalTilt n) n):=by
  have P:=SideCLT.normalizer_pos
  refine ⟨l*normalizerPrice,mul_pos lp P,?_⟩
  filter_upwards [side_relative_floor half bounds,(actual_relative_mixture ep half).eventually
     (Ioi_mem_nhds (show normalizerPrice<2*normalizerPrice by linarith))] with n hn h
  have z:0≤pooledScale θ n*twoMarked (originalTilt n) n ((innerBand ε n)ᶜ):=mul_nonneg (pooledScale_pos θ n).le
    (add_nonneg measureReal_nonneg measureReal_nonneg)
  rw [two_all_split _ _ (innerBand ε n),mul_add]
  exact ((mul_le_mul_of_nonneg_left h.le lp.le).trans hn).trans (le_add_of_nonneg_right z)
#print axioms pooled_floor_from_side
end KiwiLean.R007.BlockFourier.Temperature
