import KiwiLean.R007.OrdinaryMacroCommonDirection
/-! For every fixed positive fraction of the Durfee side, a concrete
consecutive interval of the original finite thermal cells supplies one
common independent normal direction of uniformly nonzero variance to *all*
of the surviving macroscopic cuts. The bound is independent of the mesh. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

def macroReserveBand (m:ℕ)(a:ℝ):Finset ℕ:=
  let L:=⌈(a/8)*((m:ℝ)+1)⌉₊;Finset.Ico L (2*L)

theorem macro_reserve_band {m:ℕ}(hm:0<m){a:ℝ}(a0:0<a)(a1:a≤1)(big:8≤a*((m:ℝ)+1)):
    let N:ℝ:=(m:ℝ)+1
    let s:=macroReserveBand m a
    (a/8)*N≤s.card ∧ s⊆Finset.Icc 1 m ∧ ∀j∈s,(a/8)*N≤j ∧ (j:ℝ)≤a*N:=by
  intro N s
  let L:=⌈(a/8)*N⌉₊
  have r:0<(a/8)*N:=by dsimp only [N];positivity
  have lo:(a/8)*N≤L:=Nat.le_ceil _
  have hi:(L:ℝ)<(a/8)*N+1:=Nat.ceil_lt_add_one r.le
  have lp:0<L:=by exact_mod_cast r.trans_le lo
  have nn:0≤N:=by unfold N;positivity
  have an:a*N≤N:=mul_le_of_le_one_left nn a1
  have h:{j:ℕ}→j∈s→ L≤j ∧ j<2*L:=fun {_} hj=>Finset.mem_Ico.mp hj
  have bound:∀j∈s,(a/8)*N≤j ∧ (j:ℝ)≤a*N/2:=by
    intro j hj
    have H:=h hj
    have e:(j:ℝ)<2*(L:ℝ):=by exact_mod_cast H.2
    exact ⟨lo.trans (by exact_mod_cast H.1),by linarith only [e,hi,big]⟩
  have card:s.card=L:=by change (Finset.Ico L (2*L)).card=L;rw [Nat.card_Ico];omega
  refine ⟨by simpa only [card] using lo,?_,?_⟩
  · intro j hj
    have H:=(bound j hj).2
    have jm:(j:ℝ)≤m:=by
      dsimp only [N] at H an
      have one:(1:ℝ)≤m:=by exact_mod_cast hm
      linarith only [one,H,an]
    exact Finset.mem_Icc.mpr ⟨lp.trans_le (h hj).1,by exact_mod_cast jm⟩
  · intro j hj
    exact ⟨(bound j hj).1,(bound j hj).2.trans (by linarith only [r,show a*N=8*((a/8)*N) by ring])⟩

def macroCutLoad (m:ℕ)(M:ℝ)(k:ℕ):Driving:=
  (sqrt ((m:ℝ)+1))⁻¹ • finiteCellLoad (Finset.Icc 1 m)
    (fun j=>min 1 ((k:ℝ)/j)*hybridReserveCoeff m M j)

def macroReserveFloor (a:ℝ):ℝ:=sqrt (a/8)*(exp (-(1/2:ℝ))*(a/8))

theorem genuine_uniform_macro_direction {m:ℕ}(hm:0<m){a M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(a0:0<a)(a1:a≤1)
    (big:8≤a*((m:ℝ)+1))(late:4<(m:ℝ)*(a/8)^2):
    ∃v:Driving,macroReserveFloor a≤‖v‖ ∧ ∀k:ℕ,a*((m:ℝ)+1)≤k→⟪macroCutLoad m M k,v⟫=‖v‖^2:=by
  let N:ℝ:=(m:ℝ)+1
  let s:=macroReserveBand m a
  let V:=finiteCellLoad s (hybridReserveCoeff m M)
  let c:=exp (-(1/2:ℝ))*(a/8)
  have np:0<N:=by unfold N;positivity
  have sp:=sqrt_pos.mpr np
  have rp:0<a/8:=by positivity
  have cp:0<c:=by unfold c;positivity
  obtain ⟨card,sm,edges⟩:=macro_reserve_band hm a0 a1 big
  have sum:s.card*c^2≤‖V‖^2:=true_common_macro_reserve hm mp lim rp late s (fun _ hi=>sm hi) (fun j hi=>(edges j hi).1)
  have bound:((a/8)*N)*c^2≤‖V‖^2:=(mul_le_mul_of_nonneg_right card (sq_nonneg c)).trans sum
  have floor:sqrt N*macroReserveFloor a≤‖V‖:=by
    unfold macroReserveFloor;change sqrt N*(sqrt (a/8)*c)≤_
    have expand:(sqrt N*(sqrt (a/8)*c))^2=((a/8)*N)*c^2:=by
      rw [mul_pow,mul_pow,Real.sq_sqrt np.le,Real.sq_sqrt rp.le]
      ring
    nlinarith only [expand,bound,norm_nonneg V]
  refine ⟨(sqrt N)⁻¹ • V,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp),←div_eq_inv_mul]
    exact (le_div_iff₀ sp).mpr (by simpa only [mul_comm] using floor)
  · intro k hk
    have S:⟪finiteCellLoad (Finset.Icc 1 m) (fun j=>min 1 ((k:ℝ)/j)*hybridReserveCoeff m M j),V⟫=‖V‖^2:=by
      apply finite_cell_reserve _ _ _ _ sm
      intro j hj
      have jp:0<(j:ℝ):=by exact_mod_cast (Finset.mem_Icc.mp (sm hj)).1
      rw [min_eq_left ((one_le_div jp).mpr ((edges j hj).2.trans hk)),one_mul]
    unfold macroCutLoad
    change ⟪(sqrt N)⁻¹ • _,(sqrt N)⁻¹ • V⟫=_
    rw [real_inner_smul_left,real_inner_smul_right,S,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr sp)]
    ring

theorem genuine_uniform_all_macro_strip {Ω I E:Type}[MeasurableSpace Ω][MeasurableSpace E][Countable I]
    {P:Measure Ω}[IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ:Measure E)[IsFiniteMeasure μ]{m:ℕ}(hm:0<m){a M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(a0:0<a)(a1:a≤1)
    (big:8≤a*((m:ℝ)+1))(late:4<(m:ℝ)*(a/8)^2)
    (s:Finset I)(non:s.Nonempty)(K:I→ℕ)(inRange:∀i,a*((m:ℝ)+1)≤K i)
    (f:I→E→ℝ)(meas:∀i,Measurable (f i)){δ:ℝ}(dp:0≤δ):
    (μ.prod P).real {z:E×Ω|abs (s.inf' non (fun i=>f i z.1+J (macroCutLoad m M (K i)) z.2))≤δ}≤
       (2*δ/macroReserveFloor a)*μ.real univ:=by
  have floor:0<macroReserveFloor a:=by unfold macroReserveFloor;positivity
  obtain ⟨v,size,common⟩:=genuine_uniform_macro_direction hm mp lim a0 a1 big late
  apply (true_marked_minimum_strip J law μ s non _ v (floor.trans_le size) (fun i=>common _ (inRange i)) f meas dp).trans
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) floor size) measureReal_nonneg
#print axioms genuine_uniform_macro_direction
#print axioms genuine_uniform_all_macro_strip
end KiwiLean.R007.Gaussian
