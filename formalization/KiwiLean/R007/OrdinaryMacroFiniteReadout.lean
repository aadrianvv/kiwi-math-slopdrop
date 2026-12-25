import KiwiLean.R007.OrdinaryMacroUniformReserve
import KiwiLean.R007.PhysicalIntegerLedger
import KiwiLean.R007.PhysicalIntegerPrice
/-! Bind the all-cut small-ball estimate to the actual right-hand Gaussian
input to the physical Gibbs sampler. The reserve direction is detected in
the original integer-indexed cutoff sums, not a surrogate law at one cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem physical_packet_Icc {E:Type*}[AddCommMonoid E]{m:ℕ}(hm:0<m)(f:ℕ→E):
    (∑i∈Finset.Icc 1 m,f i)=∑b:PacketIndex m,∑i:Fin (packetCount b),f (packetStart b+i.val):=by
  have H:Finset.Icc 1 m=Finset.Ico 1 (m+1):=by ext i;simp only [Finset.mem_Icc,Finset.mem_Ico];omega
  rw [H,Finset.sum_Ico_eq_sum_range,show m+1-1=m by omega]
  simpa only [add_comm 1] using physical_packet_sum hm f

theorem physical_cut_load_read {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P){m:ℕ}(hm:0<m)(M:ℝ):
    ∀ᵐz ∂P,∀k:ℕ,J (macroCutLoad m M k) z=
        @packetStep m (hybridReserveCoeff m M) (fun i=>J (logCell i) z) k/sqrt ((m:ℝ)+1):=by
  apply ae_all_iff.mpr;intro k
  let s:=Finset.Icc 1 m
  let α:=fun j:ℕ=>min 1 ((k:ℝ)/j)*hybridReserveCoeff m M j
  let g:=fun i:ℕ=>α i • J (logCell i)
  let d:ℝ:=(sqrt ((m:ℝ)+1))⁻¹
  have h:J (macroCutLoad m M k)=d • (∑i∈s,g i):=by
    simp only [macroCutLoad,finiteCellLoad,map_sum,map_smul,s,g,d,α]
  have L (i:ℕ):⇑(g i)=ᵐ[P] fun z=>α i*J (logCell i) z:=Lp.coeFn_smul _ _
  rw [h]
  filter_upwards [Lp.coeFn_smul d (∑i∈s,g i),Lp.coeFn_finsetSum s g,ae_all_iff.mpr L] with z S B C
  rw [S,Pi.smul_apply,smul_eq_mul,B,Finset.sum_apply]
  have eq:(∑i∈s,g i z)=∑i∈s,α i*J (logCell i) z:=sum_congr rfl (fun i _=>C i)
  rw [eq,physical_packet_Icc hm,div_eq_inv_mul]
  congr 1
  unfold packetStep
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro i _
  unfold α rowWeight;ring

theorem genuine_all_cut_finite_readout_strip {Ω I E:Type}[MeasurableSpace Ω][MeasurableSpace E][Countable I]
    {P:Measure Ω}[IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ:Measure E)[IsFiniteMeasure μ]{m:ℕ}(hm:0<m){a M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(a0:0<a)(a1:a≤1)
    (big:8≤a*((m:ℝ)+1))(late:4<(m:ℝ)*(a/8)^2)
    (s:Finset I)(non:s.Nonempty)(K:I→ℕ)(inRange:∀i,a*((m:ℝ)+1)≤K i)
    (f:I→E→ℝ)(meas:∀i,Measurable (f i)){δ:ℝ}(dp:0≤δ):
    (μ.prod P).real {z:E×Ω|abs (s.inf' non (fun i=>f i z.1+
      @packetStep m (hybridReserveCoeff m M) (fun j=>J (logCell j) z.2) (K i)/sqrt ((m:ℝ)+1)))≤δ}≤
       (2*δ/macroReserveFloor a)*μ.real univ:=by
  have ev:=physical_cut_load_read J hm M
  have E:{z:E×Ω|abs (s.inf' non (fun i=>f i z.1+
      @packetStep m (hybridReserveCoeff m M) (fun j=>J (logCell j) z.2) (K i)/sqrt ((m:ℝ)+1)))≤δ}=ᵐ[μ.prod P]
    {z:E×Ω|abs (s.inf' non (fun i=>f i z.1+J (macroCutLoad m M (K i)) z.2))≤δ}:=by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=P)).ae ev] with z hz
    apply propext;change _≤δ↔_≤δ
    simp_rw [hz]
  rw [measureReal_congr E]
  exact genuine_uniform_all_macro_strip J law μ hm mp lim a0 a1 big late s non K inRange f meas dp
/-- The actual ordered Gibbs input uses the reflected orientation: its
nonnegative cuts are nonpositive tests of the reference difference sheet.
This proof changes both the finite load and its own reserve direction. -/
theorem genuine_negative_finite_readout_strip {Ω I E:Type}[MeasurableSpace Ω][MeasurableSpace E][Countable I]
    {P:Measure Ω}[IsProbabilityMeasure P](J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (μ:Measure E)[IsFiniteMeasure μ]{m:ℕ}(hm:0<m){a M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M)(a0:0<a)(a1:a≤1)
    (big:8≤a*((m:ℝ)+1))(late:4<(m:ℝ)*(a/8)^2)
    (s:Finset I)(non:s.Nonempty)(K:I→ℕ)(inRange:∀i,a*((m:ℝ)+1)≤K i)
    (f:I→E→ℝ)(meas:∀i,Measurable (f i)){δ:ℝ}(dp:0≤δ):
    (μ.prod P).real {z:E×Ω|abs (s.inf' non (fun i=>f i z.1-
      @packetStep m (hybridReserveCoeff m M) (fun j=>J (logCell j) z.2) (K i)/sqrt ((m:ℝ)+1)))≤δ}≤
       (2*δ/macroReserveFloor a)*μ.real univ:=by
  let G:=fun i=>macroCutLoad m M (K i)
  have f0:0<macroReserveFloor a:=by unfold macroReserveFloor;positivity
  obtain ⟨v,bound,common⟩:=genuine_uniform_macro_direction hm mp lim a0 a1 big late
  have P₁(i:I):⟪-G i,-v⟫=‖-v‖^2:=by
    simp only [inner_neg_left,inner_neg_right,neg_neg,norm_neg]
    exact common _ (inRange i)
  have R:=true_marked_minimum_strip J law μ s non (fun i=>-G i) (-v)
    (by simpa only [norm_neg] using f0.trans_le bound) P₁ f meas dp
  rw [norm_neg] at R
  have ev:∀ᵐz ∂P,∀i:I,J (-G i) z= -(J (G i) z):=ae_all_iff.mpr (fun i=>by rw [map_neg];exact Lp.coeFn_neg _)
  have body:=ev.and (physical_cut_load_read J hm M)
  have eq:{z:E×Ω|abs (s.inf' non (fun i=>f i z.1-
      @packetStep m (hybridReserveCoeff m M) (fun j=>J (logCell j) z.2) (K i)/sqrt ((m:ℝ)+1)))≤δ}=ᵐ[μ.prod P]
    {z:E×Ω|abs (s.inf' non (fun i=>f i z.1+J (-G i) z.2))≤δ}:=by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=P)).ae body] with z h
    apply propext;change abs (s.inf' non _)≤δ ↔ abs (s.inf' non _)≤δ
    have H(i:I):f i z.1+J (-G i) z.2=f i z.1-
      @packetStep m (hybridReserveCoeff m M) (fun j=>J (logCell j) z.2) (K i)/sqrt ((m:ℝ)+1):=by
      rw [h.1 i,show J (G i) z.2=_ from h.2 (K i),sub_eq_add_neg]
    simp_rw [H]
  rw [measureReal_congr eq]
  exact R.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) f0 bound) measureReal_nonneg)
#print axioms genuine_negative_finite_readout_strip
#print axioms genuine_all_cut_finite_readout_strip
end KiwiLean.R007.Gaussian
