import KiwiLean.R007.DurfeeLocalGaussian
import Mathlib.MeasureTheory.Group.Integral
/-! Genuine dequantization of the finite-temperature Durfee-side atom.
After adding an independent lattice-cell uniform, the (translated)
step density integrates exactly to one, including the cut at side zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal Topology

theorem positive_step_integral {s:ℝ}(sp:0<s)(p:ℕ→ℝ)(h:∀j,0≤p j)(S:Summable p):
    (∫x:ℝ,(Ici (0:ℝ)).indicator (fun z:ℝ=>p ⌊z*s⌋₊) x)=(∑'j:ℕ,p j)/s:=by
  let f:=fun x:ℝ=>p ⌊x*s⌋₊
  obtain ⟨U,_⟩:=grid_partition sp
  have E(j:ℕ):IntegrableOn f (gridCell s j):=by
    have I:IntegrableOn (fun _:ℝ=>p j) (gridCell s j):=
      integrableOn_const (by rw [gridCell,Real.volume_Ico];finiteness)
    exact I.congr_fun (fun x hx=>by dsimp only [f];rw [((mem_grid sp x j).mp hx).2]) measurableSet_Ico
  have F(j:ℕ):(∫x in gridCell s j,‖f x‖)=p j/s:=by
    calc _=∫_x in gridCell s j,p j:=by
           apply setIntegral_congr_fun measurableSet_Ico
           intro x hx;dsimp only [f];rw [((mem_grid sp x j).mp hx).2,Real.norm_of_nonneg (h j)]
         _=p j/s:=by
           rw [setIntegral_const,gridCell,Real.volume_real_Ico_of_le
             (div_le_div_of_nonneg_right (by linarith:(j:ℝ)≤j+1) sp.le),smul_eq_mul]
           ring
  have I:IntegrableOn f (Ici 0):=by
    rw [←U]
    apply integrableOn_iUnion_of_summable_integral_norm E
    simpa only [F] using S.div_const s
  rw [integral_indicator measurableSet_Ici]
  exact exact_grid_integral sp p I

def dequantized (M:ℝ) (P:0<M) (x:ℝ):ℝ:=
  let s:=sqrt M;let q:=expTilt M P
  (Ici (0:ℝ)).indicator (fun z:ℝ=>s*(sideLaw q).real {⌊z*s⌋₊}) (x+b*s)

theorem dequantized_nonneg {M:ℝ} (P:0<M) (x:ℝ):0≤dequantized M P x:=by
  unfold dequantized
  exact Set.indicator_nonneg (fun _ _=>mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg) _

theorem dequantized_integral {M:ℝ} (P:0<M):(∫x:ℝ,dequantized M P x)=1:=by
  let s:=sqrt M;let q:=expTilt M P
  let f:=fun j:ℕ=>s*(sideLaw q).real {j}
  have sp:0<s:=Real.sqrt_pos.mpr P
  have F(j:ℕ):f j=s*(sideWeight q j/normalizer q):=by rw [show f j=s*(sideLaw q).real {j} from rfl,sideLaw_atom]
  have S:Summable f:=by
    simp_rw [funext F];exact ((sideWeight_summable q).div_const _).mul_left _
  have G:(∑'j:ℕ,f j)=s:=by
    simp_rw [F];rw [tsum_mul_left,tsum_div_const];change s*(normalizer q/normalizer q)=s
    rw [div_self (normalizer_pos q).ne',mul_one]
  let g:ℝ→ℝ:=(Ici (0:ℝ)).indicator (fun z=>f ⌊z*s⌋₊)
  change (∫x:ℝ,g (x+b*s))=1
  rw [integral_add_right_eq_self,show (∫x:ℝ,g x)=(∑'j:ℕ,f j)/s from
    positive_step_integral sp f (fun _=>mul_nonneg sp.le measureReal_nonneg) S,G,div_self sp.ne']

theorem dequantized_integrable {M:ℝ}(P:0<M):Integrable (dequantized M P):=
  Integrable.of_integral_ne_zero (by rw [dequantized_integral P];norm_num)

#print axioms dequantized_integral
end KiwiLean.R007.SideCLT
