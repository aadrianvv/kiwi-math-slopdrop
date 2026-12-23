import KiwiLean.R404.Dec23RswTrialSurgery
/-! An RSW-only arm-source comparison with explicit constants q_strip*q_ring.
It directly supplies the comparison tested at the history scale H by the
inside-out point/disk conditional arm coupling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set MeasureTheory RectPivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Classical

theorem rsw_source_ratio_real {R C b:ℝ}{c:Site}{H m:ℕ}{z:PhysicalPlane}{p:Icc (0:ℝ) 1}{q u:ℝ}
    (R0:0<R)(close:dist (scaledEquilateral R c) z≤C/R)(rounding:16*C≤H)(wide:1024≤H)(room:1600*(H:ℝ)≤b*R)
    (strip:StripWindow p q m)(cap:H/11≤m)(ringPrice:u≤(siteLaw p).real (openSurroundingCircuit c (36*H))):
    (u*q)*(siteLaw p).real (boxSource R c H z b)≤(siteLaw p).real (locatedDiskArm R z ((H:ℝ)/(4*R)) b):=by
  let n:=H/11
  let A:=boxSource R c H z b
  let D:=openSurroundingCircuit c (36*H)
  let B:=horizontalRect c.1 c.2 (803*n) n
  let μ:=siteLaw p
  have inside:2*((8*H+2:ℕ):ℝ)+C<b*R:=by
    push_cast
    have H0:(1024:ℝ)≤H:=by exact_mod_cast wide
    linarith only [rounding,room,H0]
  have rA:=boxSource_reads R0 close inside
  have rD:=readsColors_openSurroundingCircuit c (36*H)
  have rB:=local_reads (local_horizontalRect c.1 c.2 (803*n) n)
  have iA:=boxSource_inc R c H z b
  have iD:=openSurroundingCircuit_increasing c (36*H)
  have iB:=upper_increasing (upper_horizontalRect c.1 c.2 (803*n) n)
  have fA:=finite_locatedDisk R0 z (b+R⁻¹)
  have fD:=finite_circuitTestBand c (36*H)
  have fB:=axisRectangle_finite c.1 c.2 (803*n) n
  have pair:=siteLaw_finite_harris p fD fB rD rB iD iB
  have rr:ReadsColors (circuitTestBand c (36*H)∪axisRectangle c.1 c.2 (803*n) n) (D∩B):=fun _ _ he=>
    and_congr (rD (fun _ hx=>he (Or.inl hx))) (rB (fun _ hx=>he (Or.inr hx)))
  have inc:IncreasingColors (D∩B):=fun _ _ h le=>⟨iD h.1 le,iB h.2 le⟩
  have both:=siteLaw_finite_harris p fA (fD.union fB) rA rr iA inc
  have rect:q≤μ.real B:=(strip.lower n (by dsimp only [n];omega) cap).trans (move_horizontal p c.1 c.2 (803*n) n)
  have G:u*q≤μ.real (D∩B):=(mul_le_mul ringPrice rect strip.pos.le measureReal_nonneg).trans pair
  calc (u*q)*μ.real A=μ.real A*(u*q):=mul_comm _ _
       _≤μ.real A*μ.real (D∩B):=mul_le_mul_of_nonneg_left G measureReal_nonneg
       _≤μ.real (A∩(D∩B)):=both
       _≤_:=measureReal_mono (actual_strip_splice R0 close rounding wide room) (measure_ne_top _ _)

def trialRswCoeff (u q:ℝ):ℝ≥0:=max 1 ((u*q)⁻¹).toNNReal

theorem rsw_source_ratio {R C b:ℝ}{c:Site}{H m:ℕ}{z:PhysicalPlane}{p:Icc (0:ℝ) 1}{q u:ℝ}
    (R0:0<R)(close:dist (scaledEquilateral R c) z≤C/R)(rounding:16*C≤H)(wide:1024≤H)(room:1600*(H:ℝ)≤b*R)
    (strip:StripWindow p q m)(cap:H/11≤m)(up:0<u)(ringPrice:u≤(siteLaw p).real (openSurroundingCircuit c (36*H))):
    siteLaw p (boxSource R c H z b)≤(trialRswCoeff u q:ℝ≥0∞)*siteLaw p (locatedDiskArm R z ((H:ℝ)/(4*R)) b):=by
  have paid:=rsw_source_ratio_real R0 close rounding wide room strip cap ringPrice
  have pos:=mul_pos up strip.pos
  have cmp:(u*q)⁻¹≤(trialRswCoeff u q:ℝ):=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]
  calc _≤(u*q)⁻¹*(siteLaw p).real (locatedDiskArm R z ((H:ℝ)/(4*R)) b):=by
         rw [←div_eq_inv_mul,le_div_iff₀ pos,mul_comm]
         exact paid
       _≤_:=mul_le_mul_of_nonneg_right cmp measureReal_nonneg

#print axioms rsw_source_ratio
end KiwiLean.R404.Triangular.PlaneFusion