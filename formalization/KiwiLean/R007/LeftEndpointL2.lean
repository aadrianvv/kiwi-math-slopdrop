import KiwiLean.R007.ActualLeftEndpoint
/-! Genuine L² convergence at every fixed integer cut for a full
unconditioned Boltzmann pair, not just for its exponential proxy.
The same product coordinates work simultaneously for all cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem signedCutErrorLp (M:ℝ) (hM:0<M) (d k:ℕ) : MemLp (@signedCutError d M k) 2 ((expNoise d).prod (expNoise d)) := by
  let f:=rowLoss (fun i:Fin d=>meshStep M i.val) (fun i=>meshWeight k i.val)
  have L : MemLp f 2 (expNoise d) := rowLossLp _ _ (fun i=>by dsimp [meshStep];positivity)
      (fun i=>le_min (by norm_num) (by positivity))
  exact (memLp_congr_ae (ae_of_all _ fun z=>(signedCutError_eq M k z))).mpr
     ((L.comp_fst (expNoise d)).sub (L.comp_snd (expNoise d)))

theorem actualEndLp (M:ℝ) (hM:0<M) (d k:ℕ): MemLp (actualEnd M d k) 2 refLaw := by
  let A:=expBasket (capRatio k) (Ioc 0 d)
  let B:=fun z=>signedCutError M k (readWings d z)
  have E:MemLp A 2 refLaw:=expBasketLp _ _
  have F:MemLp B 2 refLaw:=(signedCutErrorLp M hM d k).comp_measurePreserving (readWings_law d)
  apply (memLp_congr_ae (g:=A-B) (ae_of_all _ fun z=>?_)).mpr (E.sub F)
  change actualEnd M d k z = expBasket (capRatio k) (Ioc 0 d) z-signedCutError M k (readWings d z)
  rw [←readWings_contrast];unfold signedCutError actualEnd;ring

def actualEndPoint (M:ℝ) (hM:0<M) (k n:ℕ):Lp ℝ 2 refLaw:=
  (actualEndLp M hM (n+1) k).toLp _

theorem true_ref_dist (M:ℝ) (hM:0<M) (k n:ℕ) :
    dist (refTrunc k n) (actualEndPoint M hM k n) ≤
     Real.sqrt (((n:ℝ)+1)*(k:ℝ)^2/(2*M^2)) := by
  rw [dist_eq_norm]
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  unfold refTrunc actualEndPoint
  rw [←MemLp.toLp_sub,←real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ = ∫z:RefSpace,(expBasket (capRatio k) (Ioc 0 (n+1)) z-actualEnd M (n+1) k z)^2 ∂refLaw := by
      apply integral_congr_ae
      let F:RefSpace→ℝ:=expBasket (capRatio k) (Ioc 0 (n+1))-actualEnd M (n+1) k
      let hF:MemLp F 2 refLaw:=(expBasketLp _ _).sub (actualEndLp M hM _ _)
      filter_upwards [hF.coeFn_toLp] with z hz
      change ((hF.toLp F) z)*((hF.toLp F) z)=_
      rw [hz];simp [F,pow_two]
    _ ≤ _ := by simpa only [Nat.cast_add,Nat.cast_one] using actualEnd_error M hM (n+1) k

/-- Only n→∞ and d/M²→0 are needed; in the true Durfee window
d is of order M. The limiting object depends on k, not the array sizes. -/
theorem exact_left_endpoint_converges (k:ℕ):
    ∃Z:Lp ℝ 2 refLaw, Tendsto (refTrunc k) atTop (𝓝 Z) ∧
      ∀(M:ℕ→ℝ) (hM:∀j,0<M j) (d:ℕ→ℕ),Tendsto d atTop atTop →
        Tendsto (fun j=>((d j:ℝ)+1)/(M j)^2) atTop (𝓝 0) →
        Tendsto (fun j=>actualEndPoint (M j) (hM j) k (d j)) atTop (𝓝 Z) := by
  obtain ⟨Z,hZ⟩:=ref_series_converges k
  refine ⟨Z,hZ,?_⟩
  intro M hM d hd hscale
  apply (hZ.comp hd).congr_dist
  apply squeeze_zero (fun _=>dist_nonneg) (fun j=>true_ref_dist (M j) (hM j) k (d j))
  have SC : Tendsto (fun j=>((d j:ℝ)+1)*(k:ℝ)^2/(2*(M j)^2)) atTop (𝓝 0) := by
    convert hscale.mul_const ((k:ℝ)^2/2) using 1 <;> (try funext j) <;> ring
  simpa only [Real.sqrt_zero] using SC.sqrt

#print axioms exact_left_endpoint_converges
end KiwiLean.R007.BlockFourier
