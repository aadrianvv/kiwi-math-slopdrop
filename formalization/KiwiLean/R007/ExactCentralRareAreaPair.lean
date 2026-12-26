import KiwiLean.R007.ExactConditionalPairedLLT
import KiwiLean.R007.ExactPooledPhysicalCenter
import KiwiLean.R007.PaddedSidePrice
import KiwiLean.R007.ExactMarkedSideMixture

/-! No placeholders for the moving target, Durfee side, lattice span,
variance, or Boltzmann parameter. On every physical central side, the
true all-inequalities event and its neighbors n,n+1 have asymptotically
the ordinary (pooled) exact-area price times the genuine sign probability.
This does not identify that still-rare sign probability's amplitude. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT
open scoped ENNReal NNReal Topology

theorem actual_central_rare_area_pair (d:ℕ→ℕ){u:ℝ}
    (loclim:Tendsto (fun n=>loc (temperature n) (d n)) atTop (𝓝 u)):
    Tendsto (fun n=> (temperature n * sqrt (temperature n)) *
       ((jointAtom (temperature_pos n) (d n) n+jointAtom (temperature_pos n) (d n) (n+1))/
         signPrice (temperature_pos n) (d n))) atTop (𝓝 (2*conditionalPrice u)):=by
  have P:0<b:=Real.log_pos (by norm_num)
  have B:=macroscopic_side_of_loc temperature temperature_pos temperature_large d loclim
  have C:=actual_integer_saddle d loclim
  have F:=conditional_area_paired_local_limit temperature d id temperature_pos temperature_large P B
    (x:=-(4*b)*u) (by simpa only[id_eq,physical_center_exact (temperature_pos _) _] using C)
  rw [physical_density_exact u] at F
  apply F.congr
  intro n
  simp only[size_posterior_atom,id_eq,jointAtom,add_div]

theorem genuine_central_pool_ratio (d:ℕ→ℕ){u:ℝ}
    (loclim:Tendsto (fun n=>loc (temperature n) (d n)) atTop (𝓝 u)):
    Tendsto (fun n=> (jointAtom (temperature_pos n) (d n) n+jointAtom (temperature_pos n) (d n) (n+1))/
       (2*signPrice (temperature_pos n) (d n)*
         (pairLaw (boltzTilt (temperature n) (temperature_pos n)) (d n)).real (sizeFiber n (d n)))) atTop (𝓝 1):=by
  have A:=actual_central_rare_area_pair d loclim
  have B:=(actual_side_price d loclim).const_mul 2
  have R:=A.div B (mul_pos (by norm_num) (conditionalPrice_pos u)).ne'
  rw[div_self (mul_pos (by norm_num) (conditionalPrice_pos u)).ne'] at R
  apply R.congr
  intro n
  let s:=temperature n*sqrt (temperature n)
  have sp:s≠0:=(mul_pos (temperature_pos n) (sqrt_pos.2 (temperature_pos n))).ne'
  change (s*((_+_)/_))/(2*(s*_))=_
  field_simp [sp]

#print axioms genuine_central_pool_ratio
end KiwiLean.R007.BlockFourier.Temperature

