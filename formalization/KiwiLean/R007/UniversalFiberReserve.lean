import KiwiLean.R007.PaddedPhysicalIdentity
import KiwiLean.R007.TerminalReserve
import KiwiLean.R007.ActualSidePrice
/-! All shifts, all observed sides containing a fixed macroscopic block.
A single physical wing pays for an exact size. No asymptotic or central
hypothesis about the remaining columns or the other wing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open ProbabilityTheory MeasureTheory Filter Finset Set Real KiwiLean.R007.BlockFourier
open scoped ENNReal

theorem sum_atom_from_right (μ ν:Measure ℕ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {C:ℝ}(p:0≤C)(cap:∀m,ν.real {m}≤C)(k:ℕ):(sumChargeLaw μ ν).real {k}≤C:=by
  let c:=ENNReal.ofReal C
  have P (m:ℕ):ν {m}≤c:=by
    simpa only [ofReal_measureReal (μ:=ν) (s:={m}) (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (cap m)
  have Z:=reserve_atom_bound μ ν id measurable_id Set.univ MeasurableSet.univ k c P
  simp only [Set.mem_univ,true_and,id_eq,measure_univ,mul_one] at Z
  change (((μ.prod ν).map (fun q:ℕ×ℕ=>q.1+q.2)) {k}).toReal≤C
  rw [Measure.map_apply (by fun_prop : Measurable (fun q:ℕ×ℕ=>q.1+q.2)) (measurableSet_singleton k)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top Z).trans_eq (ENNReal.toReal_ofReal p)

theorem sum_atom_from_left (μ ν:Measure ℕ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {C:ℝ}(p:0≤C)(cap:∀m,μ.real {m}≤C)(k:ℕ):(sumChargeLaw μ ν).real {k}≤C:=by
  rw [atom_same_of_char (sumChargeLaw μ ν) (sumChargeLaw ν μ) k (fun t=>by rw [char_sum,char_sum,mul_comm])]
  exact sum_atom_from_right ν μ p cap k

def reservationConstant (B:ℝ):ℝ:=(sqrt (128*Real.pi/exp (-B))+(2*Real.pi)*(1/(exp (-B)/64)^2))/(2*Real.pi)
theorem reservationConstant_pos (B:ℝ):0<reservationConstant B:=by unfold reservationConstant;positivity

theorem original_fibre_cap (M:ℝ)(P:0<M)(B:ℝ)(n d N:ℕ)(npos:0<N)
    (fit:2*N≤d)(length:((2*N:ℕ):ℝ)≤B*M):
    (pairLaw (boltzTilt M P) d).real (sizeFiber n d)≤reservationConstant B/((N:ℝ)*sqrt (N:ℝ)):=by
  let q:=boltzTilt M P
  let c:=reservationConstant B/((N:ℝ)*sqrt (N:ℝ))
  have NP:0<(N:ℝ):=by exact_mod_cast npos
  have C:0≤c:=div_nonneg (reservationConstant_pos B).le (by positivity)
  have L (k): (packetLaw q 0 (2*N)).real {k}≤c:=by
    have H:=terminal_boltzmann_atom M P B N 0 npos (by simpa only [Nat.zero_add] using length) k
    simp only [Nat.zero_add] at H
    change _≤reservationConstant B/((N:ℝ)*sqrt (N:ℝ))
    apply (le_div_iff₀ (mul_pos NP (sqrt_pos.mpr NP))).mpr
    apply (le_div_iff₀ (by positivity:0<2*Real.pi)).mpr
    simpa only [packetLaw,Nat.zero_add,one_mul,mul_comm,mul_left_comm,mul_assoc] using H
  have cap(m): (packetLaw q 0 d).real {m}≤c:=by
    rw [show d=2*N+(d-2*N) by omega,packet_append_law]
    exact sum_atom_from_left _ _ C L m
  by_cases f:d^2≤n
  · rw [fiber_double_atom q n d f]
    simpa only [sumChargeLaw,doubleChargeLaw,packetLaw,Nat.zero_add] using
      sum_atom_from_right (packetLaw q 0 d) (packetLaw q 0 d) C cap (integerSurplus n d)
  · have E:sizeFiber n d=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx;change d^2+arrayMass x.1+arrayMass x.2=n at hx;omega
    rw [E,measureReal_empty];exact C

#print axioms original_fibre_cap
end KiwiLean.R007.SideCLT
