import KiwiLean.R007.AtomSmooth

/-! # Uniform O(N⁻³) lattice Lipschitz bound for the unobserved geometric packet -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Classical Topology

def packetMoment : ℝ := ∫ z : ℝ, |z| * exp (-(exp (-1)/(128*1))*z^2)
def smoothC := (packetMoment + 2*π^2)/(2*π)

theorem smooth_pos : 0 < smoothC := by
  have hp : 0 ≤ packetMoment := integral_nonneg fun _ => by positivity
  unfold smoothC
  positivity

theorem packet_angular {M : ℝ} (hM : 0 < M) {N m w : ℕ} (hN : 1 ≤ N)
    (hw : 2*N ≤ w) (hm : ((m+2*N:ℕ):ℝ) ≤ M)
    (ht : (N:ℝ)^3 * exp (-(exp (-1)*(N:ℝ)/32)) ≤ 1) :
    angularCost (packetLaw (boltzTilt M hM) m w) ((N:ℝ)*√N) ≤ packetMoment + 2*π^2 := by
  let q := boltzTilt M hM
  let s := (N:ℝ)*√N
  let r := exp (-1)
  let μ := packetLaw q m w
  let A := Ioc (-π*s) (π*s)
  let p (i : Fin (2*N)) := geomSuccess q (m+i.val)
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s^2 = (N:ℝ)^3 := by unfold s; rw [mul_pow,sq_sqrt hn.le]; ring
  have hr : 0 < r := exp_pos _
  have hp (i : Fin (2*N)) : p i ≠ 0 := geomSuccess_ne_zero _ _
  have hf (i : Fin (2*N)) : r ≤ 1-(p i:ℝ) := by
    change exp (-1) ≤ 1-(1-exp (-1/M)^(m+i.val+1))
    rw [sub_sub_cancel,←Real.exp_nat_mul,exp_le_exp]
    have hi : ((m+i.val+1:ℕ):ℝ) ≤ M :=
      le_trans (by exact_mod_cast (show m+i.val+1 ≤ m+2*N by omega)) hm
    rw [←mul_div_assoc,le_div_iff₀ hM]
    linarith
  have bound (z : ℝ) : ‖chargeChar μ (z/s)‖ ≤ ‖atomIntegrand (chargeLaw (m+1) p) 0 (z/s)‖ := by
    have hu : μ = sumChargeLaw (chargeLaw (m+1) p) (packetLaw q (m+2*N) (w-2*N)) := by
      have hh := packet_append_law q m (2*N) (w-2*N)
      rw [Nat.add_sub_of_le hw] at hh
      exact hh
    rw [hu,char_sum,norm_mul,atomIntegrand_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_char _ _)
  let F (z : ℝ) := |z| * exp (-(r/(128*1))*z^2)
  let B := π*s*exp (-(r*(N:ℝ)/32))
  have dom (z : ℝ) (hz : z ∈ A) : |z| *‖chargeChar μ (z/s)‖ ≤ F z + B := by
    have hny : |z| ≤ π*s := abs_le.mpr ⟨by linarith [hz.1],hz.2⟩
    rcases le_total |z| (2*s/(N:ℝ)) with h|h
    · have h1 := normalized_arc_near N (m+1) hN p hp hr hs zero_lt_one hf
        (by rw [one_mul,hs2]) 0 z h hny
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ((bound z).trans h1)
        (abs_nonneg _)) (by unfold B; positivity)
    have h1 := normalized_arc_far N (m+1) hN p hp hr hs hf 0 z h hny
    exact le_add_of_nonneg_of_le (by unfold F; positivity)
      (mul_le_mul hny ((bound z).trans h1) (norm_nonneg _) (by positivity))
  have hi : Integrable F := by
    simpa only [F,abs_mul,abs_of_pos (exp_pos _)] using
      (integrable_mul_exp_neg_mul_sq (show 0 < r/(128*1) by positivity)).abs
  have hc : IntegrableOn (fun _ => B) A := continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi' : IntegrableOn F A := hi.restrict
  have hfar : (∫ _ in A, B) ≤ 2*π^2 := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by nlinarith [pi_pos])]
    have ht' : s^2*exp (-(r*(N:ℝ)/32)) ≤ 1 := by rw [hs2]; exact ht
    apply le_trans _ (mul_le_of_le_one_right (by positivity : 0 ≤ 2*π^2) ht')
    unfold B
    exact le_of_eq (by ring)
  apply le_trans (b:=∫ z in A,F z+B) (integral_mono_of_nonneg
    (ae_of_all _ (fun z => by positivity)) (hi'.add hc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ dom)))
  rw [integral_add hi' hc]
  exact add_le_add (setIntegral_le_integral hi (ae_of_all _ fun z => by unfold F; positivity)) hfar

theorem packet_smooth :
    ∀ᶠ N : ℕ in atTop, ∀ {M : ℝ} (hM : 0 < M) {m w : ℕ}, 2*N ≤ w →
      ((m+2*N:ℕ):ℝ) ≤ M → ∀ n x y : ℕ,
      (N:ℝ)^3 * |offsetPrice (packetLaw (boltzTilt M hM) m w) n x -
        offsetPrice (packetLaw (boltzTilt M hM) m w) n y| ≤ smoothC * |(x:ℝ)-y| := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (exp (-1)/32)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (ge_mem_nhds zero_lt_one)] with N hN h
  intro M hM m w hw hm n x y
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh : (N:ℝ)^3 * exp (-(exp (-1)*(N:ℝ)/32)) ≤ 1 := by
    rw [show -(exp (-1)*(N:ℝ)/32) = -(exp (-1)/32)*(N:ℝ) by ring]
    simpa only [Function.comp_apply,Real.rpow_ofNat] using h
  have ha := packet_angular hM hN hw hm hh
  have he := offset_difference (packetLaw (boltzTilt M hM) m w) n x y
    (show 0 < (N:ℝ)*√N by positivity)
  rw [show ((N:ℝ)*√N)^2 = (N:ℝ)^3 by rw [mul_pow,sq_sqrt hn.le]; ring] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*π by positivity)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans_eq
  unfold smoothC
  field_simp

#print axioms packet_smooth
end KiwiLean.R007.BlockFourier
