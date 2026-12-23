import KiwiLean.S0002.LaurentReconstruction
import KiwiLean.S0002.FullReducedVariation

/-! Fourier computation of the second variation for the displayed 18-term
perturbation, for every physical frame and every AC finite-energy normal
profile.  All three dropped frequencies are eliminated here analytically. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Complex Real CircleLaurent MeasureTheory Jacobi Spectral
open scoped Interval

def Q (F : ℝ→ℝ) : ℝ :=
  (∫ t in (0:ℝ)..period,(F t-F (t+π/2))*(F t-F (t+π/2)))/2+
  (∫ t in (0:ℝ)..period,deriv F t*deriv F t)/2+
  (∫ t in (0:ℝ)..period,deriv F t * deriv (fun s ↦ F (s+π/2)) t)
def forcing (A : ℝ→ℝ) (t : ℝ) : ℝ := A t+deriv (fun s ↦ A (s+π/2)) t

theorem physical_tangential (e g : Vec) : Q (physicalF e g)=tangential evens (amp (Fpoly e g)) := by
  let E := amp (Fpoly e g)
  let c := ((Fpoly e g).coeff 0).re
  let S := insert 2 evens
  have K : physicalF e g=fun t ↦ c+expansion S E t := funext (physicalF_eq e g)
  have exactQ : Q (physicalF e g)=tangential S E := by
    rw [K]; unfold Q tangential
    simp only [add_sub_add_left_eq_sub,deriv_const_add']
  have ht (m) (hm : m∈evens) : 0<m := by
    have H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1;omega
  have hs (m) (hm : m∈S) : 0<m := by rcases Finset.mem_insert.mp hm with rfl|h;decide;exact ht m h
  rw [exactQ,tangential_exact S hs,tangential_exact evens ht]
  simp [S,E,Finset.sum_insert (show 2∉evens by decide),second_mode]

private theorem force_sum (S : Finset ℕ) (a : ℕ→Amplitude) (t : ℝ) :
    forcing (expansion S a) t=expansion S (fun m ↦ force m (a m)) t := by
  have K : (fun s ↦ expansion S a (s+π/2))=expansion S (fun m ↦ rotate m (a m)) := by
    funext x;unfold expansion;simp_rw [harmonic_shift]
  have D : deriv (expansion S (fun m ↦ rotate m (a m))) t=
      expansion S (fun m ↦ derivative m (rotate m (a m))) t :=
    (HasDerivAt.fun_sum fun m (_ : m∈S) ↦ harmonic_derivative m (rotate m (a m)) t).deriv
  rw [forcing,K,D]; unfold expansion;rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro m _; unfold force harmonic add;dsimp;ring

theorem physical_forcing (e g n : Vec) : forcing (physicalA e g n)=
    expansion odds (fun m ↦ force m (amp (Apoly e g n) m)) := by
  let a := amp (Apoly e g n)
  have k := funext (physicalA_eq e g n)
  rw [k];funext t;rw [force_sum];unfold expansion
  simp [Finset.sum_insert (show 1∉odds by decide),odd_force 1 (by decide),multiplier,scale,harmonic]

/-- Genuine normalized second-variation certificate as read directly from
positive Laurent coefficients of the actual physical functions. -/
def qStar (e g n : Vec) : ℝ := reduced used (amp (Fpoly e g)) (amp (Apoly e g n))

theorem actual_second_variation_lower (e g n : Vec) (η : ℝ→ℝ)
    (ha : AbsolutelyContinuousOnInterval η 0 period) (hd : MemLp (deriv η) 2 dμ)
    (ho : Function.Antiperiodic η π) :
    π*qStar e g n ≤ Q (physicalF e g)+action (forcing (physicalA e g n)) η (deriv η) := by
  rw [physical_tangential,physical_forcing]
  exact reduced_lower_all_AC used (fun m hm ↦ (Finset.mem_Icc.mp hm).1) _ _ η ha hd ho

#print axioms physical_tangential
#print axioms physical_forcing
#print axioms actual_second_variation_lower
end
end KiwiLean.S0002.PhysicalFourier
