import KiwiLean.R007.ExactUnequalAllMeanCuts
import KiwiLean.R007.ExactPinnedToleranceTail
import KiwiLean.R007.ExactTrueReserveSequence
/-! Remove size-dependent constants from the double-pinned tail price.
In a fixed Durfee saddle band, the true unequal-side drift is at most
3 times the difference of the (CLT-scale) side locations. Each
consecutive lattice reserve costs O(M^-3/2), uniformly at every
allowed moving side and original integer input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix Temperature
open scoped ENNReal Topology
theorem central_offset_envelope :∃r>0,∀(M:ℝ)(mp:0<M)(d e:ℕ),
    |(d:ℝ)/M-SideCLT.b|<r → |(e:ℝ)/M-SideCLT.b|<r →
    |(SideCLT.sideCount (boltzTilt M mp) d-SideCLT.sideCount (boltzTilt M mp) e)/sqrt M|≤
      3*|SideCLT.loc M d-SideCLT.loc M e|:=by
  obtain ⟨r,rp,H⟩:=Metric.continuousAt_iff.mp SideCLT.cellCount_continuous 1 zero_lt_one
  refine ⟨r,rp,?_⟩;intro M mp d e u v
  have K:=SideCLT.sideCount_window mp (fun x=>|x-SideCLT.b|<r) (fun x hx=>by
    have q:=H (by simpa only[Real.dist_eq] using hx)
    simpa only[Real.dist_eq,SideCLT.cellCount_at_modal] using q.le) (fun _ hx=>hx) d e u v
  let s:=fun i=>SideCLT.sideCount (boltzTilt M mp) i
  have E:s d-s e=((s d-2*(d:ℝ))-(s e-2*(e:ℝ)))+2*((d:ℝ)-e):=by ring
  have S:|s d-s e|≤3*|(d:ℝ)-e|:=by
    rw[E];apply (abs_add_le ..).trans
    rw[abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
    linarith only[K]
  have sp:=sqrt_pos.mpr mp
  rw [abs_div,abs_of_pos sp]
  have D:SideCLT.loc M d-SideCLT.loc M e=((d:ℝ)-e)/sqrt M:=by unfold SideCLT.loc;ring
  rw[D,abs_div,abs_of_pos sp]
  exact (div_le_div_of_nonneg_right S sp.le).trans_eq (by ring)

def reserveConstant (C:ℝ):ℝ:=(sqrt (128*Real.pi/exp (-C))+(2*Real.pi)*(1/(exp (-C)/64)^2))/(2*Real.pi)
theorem reserveConstant_pos (C:ℝ):0<reserveConstant C:=by unfold reserveConstant;positivity
theorem true_fee {M h:ℝ}(mp:0<M)(hp:0<h)(C:ℝ)(N:ℕ)(span:h*M≤(N:ℝ)):
    (M*sqrt M)*(atomFee C N).toReal≤reserveConstant C/(h*sqrt h):=by
  have np:0<(N:ℝ):=(mul_pos hp mp).trans_le span
  have k:h*M*sqrt (h*M)≤(N:ℝ)*sqrt N:=mul_le_mul span (sqrt_le_sqrt span) (sqrt_nonneg _) np.le
  rw [sqrt_mul hp.le] at k
  have K:(atomFee C N).toReal=reserveConstant C/((N:ℝ)*sqrt N):=by
    unfold atomFee reserveConstant
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw[K]
  have np':0<(N:ℝ)*sqrt N:=mul_pos np (sqrt_pos.mpr np)
  have hp':0<h*sqrt h:=mul_pos hp (sqrt_pos.mpr hp)
  calc _ = (reserveConstant C*(M*sqrt M))/((N:ℝ)*sqrt N):=by ring
       _ ≤ reserveConstant C/(h*sqrt h):=by
           apply (div_le_div_iff₀ np' hp').mpr
           calc _ = reserveConstant C*(h*M*(sqrt h*sqrt M)):=by ring
                _ ≤ _ :=mul_le_mul_of_nonneg_left k (reserveConstant_pos C).le
#print axioms central_offset_envelope
#print axioms true_fee
end KiwiLean.R007.BlockFourier.MacroBridge

