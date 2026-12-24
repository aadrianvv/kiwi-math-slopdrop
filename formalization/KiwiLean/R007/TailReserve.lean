import KiwiLean.R007.TailTicket

/-! # Exact area at a typical prefix retains the unconditional lattice price -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w N : ℕ} {M : ℝ}

def ticketCap (N : ℕ) := reservationConstant 1 / ((N:ℝ)*sqrt N)
theorem ticketCap_nonneg (N : ℕ) : 0 ≤ ticketCap N :=
  div_nonneg (reservationConstant_pos _).le (by positivity)

theorem ticket_bound (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (n : ℕ) (u : ArrayPair m) (x : Fin w → ℕ) :
    ticket (boltzTilt M hM) n u x ≤ ticketCap N := by
  let k := (m+w)^2 + blockCharge (m+1) x + charge u
  apply le_trans _ (packet_cap M hM m w N hN hw (by simpa only [one_mul] using hm) (n-k))
  refine measureReal_mono ?_
  intro y hy
  exact show y = n-k by change y+k=n at hy; omega

theorem completion_bound (hM : 0 < M) (hN : 0 < N) (hw : 2*N ≤ w)
    (hm : ((m+2*N:ℕ):ℝ) ≤ M) (n : ℕ) (u : ArrayPair m) :
    completion (boltzTilt M hM) m w n u ≤ ticketCap N := by
  rw [completion_eq]
  apply (integral_mono (ticket_int _ _ _) (integrable_const _) (ticket_bound hM hN hw hm n u)).trans_eq
  simp

theorem completion_price :
    ∀ᶠ N : ℕ in atTop, ∀ {M : ℝ} (hM : 0 < M) {m w : ℕ}, 0 < m → 2*N ≤ w →
      ((m+2*N:ℕ):ℝ) ≤ M → ∀ {R : ℝ}, 0 < R → ∀ (n : ℕ) (u : ArrayPair m),
      u ∈ typical hM m R →
      let q := boltzTilt M hM
      (pairLaw q (m+w)).real (sizeFiber n (m+w)) ≤
        completion q m w n u + smoothC * (M*√(m:ℝ)*(4*R)) / (N:ℝ)^3 +
        ticketCap N * (pairLaw q m).real (typical hM m R)ᶜ := by
  filter_upwards [completion_smooth,eventually_gt_atTop (0:ℕ)] with N h hN
  intro M hM m w hp hw hm R hr n u hu q
  let μ := pairLaw q m
  let A := (typical hM m R)ᶜ
  let B := completion q m w n u + smoothC * (M*√(m:ℝ)*(4*R)) / (N:ℝ)^3
  have hb : 0 ≤ B := by
    have := smooth_pos
    exact add_nonneg measureReal_nonneg (by positivity)
  have he (v : ArrayPair m) :
      completion q m w n v ≤ B + A.indicator (fun _ => ticketCap N) v := by
    by_cases hv : v ∈ typical hM m R
    · rw [Set.indicator_of_notMem (show v ∉ A from fun hh => hh hv),add_zero]
      apply sub_le_iff_le_add'.mp
      rw [le_div_iff₀' (by positivity)]
      exact (h hM hw hm n v u).trans (mul_le_mul_of_nonneg_left (typical_range hM hp hv hu)
        smooth_pos.le)
    rw [Set.indicator_of_mem (show v ∈ A from hv)]
    exact le_add_of_nonneg_of_le hb (completion_bound hM hN hw hm n v)
  rw [fiber_int]
  have hi : Integrable (A.indicator (fun _ => ticketCap N)) μ :=
    (integrable_const _).indicator (Set.to_countable _).measurableSet
  have hi' : Integrable (fun v => B + A.indicator (fun _ => ticketCap N) v) μ :=
    (integrable_const _).add hi
  apply (integral_mono (completion_int q _ _ _) hi' he).trans_eq
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul,mul_comm _ (ticketCap N)]

#print axioms completion_price
end KiwiLean.R007.Switch.Low
