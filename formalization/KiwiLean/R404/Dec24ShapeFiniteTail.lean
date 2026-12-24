import KiwiLean.R404.Dec24ShapePrefixNecessary
import KiwiLean.R404.TriangularPatchConditioning
/-! Exact fixed-scale coarse-path bound retaining the independently necessary
root one-arm cost. The unconditioned mass window is the real cluster mass
cutoff, not a rescaled surrogate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Function MeasureTheory
open scoped ENNReal Classical BigOperators
theorem finite_box_tail {H m k G V:ℕ}(hp:0<H)(cap:V<(G+1)*k)
    (p:Set.Icc (0:ℝ) 1) {η:ℝ}(ep:0≤η)(eo:η≤1)
    (tiny:(siteLaw p).real (annularLight (5*H) k)≤η):
    (siteLaw p).real {ω:Config | ((coarseReach H m:ℕ):ℝ≥0∞)≤clusterRadius ω ∧ clusterVolume ω≤(V:ℕ∞)}≤
      (82418:ℝ)^m*((siteLaw p).real (fullPlaneArm 0 H)*η^(m-G)):=by
  let A:=fullPlaneArm (0:Site) H
  let W (P:CoarsePrefix m):=manyBad A (prefBad H k P) (m-G)
  have read:ReadsColors (boxAround 0 H) A:=by
    intro ω ν he
    exact Iff.of_eq (fullPlaneArm_reads 0 H (ω:=ω) (ω':=ν) (fun _ hx=>he ((finite_boxAround 0 H).mem_toFinset.mp hx)))
  have price (P:CoarsePrefix m):(siteLaw p).real (W P)≤(2:ℝ)^m*((siteLaw p).real A*η^(m-G)):=by
    have pair:Pairwise (Disjoint on prefBox H P):=fun i j ne=>prefix_boxes_disjoint hp P
      (fun e=>ne (Fin.succ_injective _ e))
    have R (i:Fin m):ReadsColors (prefBox H P i) (prefBad H k P i):=by
      simpa only [prefBox,prefBad,show 8*(5*H)=40*H by omega] using
        badAt_reads (patchCenter H (P.center i.succ)) (5*H) k
    simpa only [Fintype.card_fin,W] using
      root_many_bad p (boxAround 0 H) _ (finite_boxAround _ _) (fun _=>finite_boxAround _ _)
        pair (prefix_away hp P) read R ep eo (fun i=>(badAt_price p _ _ _).trans_le tiny) (m-G)
  have z:0≤(2:ℝ)^m*((siteLaw p).real A*η^(m-G)):=mul_nonneg (by positivity) (mul_nonneg measureReal_nonneg (pow_nonneg ep _))
  calc
    _ ≤ (siteLaw p).real (⋃P:CoarsePrefix m,W P):=measureReal_mono (prefix_necessary hp cap)
    _ ≤ ∑P:CoarsePrefix m,(siteLaw p).real (W P):=measureReal_iUnion_fintype_le _
    _ ≤ ∑_P:CoarsePrefix m,(2:ℝ)^m*((siteLaw p).real A*η^(m-G)):=Finset.sum_le_sum fun P _=>price P
    _ = (Fintype.card (CoarsePrefix m):ℝ)*((2:ℝ)^m*((siteLaw p).real A*η^(m-G))):=by simp
    _ ≤ (41209:ℝ)^m*((2:ℝ)^m*((siteLaw p).real A*η^(m-G))):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast prefix_count m) z
    _ = _:=by rw [←mul_assoc,←mul_pow];norm_num [A]
/-- Fixed small failure probability suffices, even though its corresponding
mass threshold k can be tiny: this changes only the constant 200000^G. -/
theorem finite_exponential_tail {H m k G V:ℕ}(hp:0<H)(cap:V<(G+1)*k)
    (p:Set.Icc (0:ℝ) 1)
    (tiny:(siteLaw p).real (annularLight (5*H) k)≤(200000:ℝ)⁻¹):
    (siteLaw p).real {ω:Config | ((coarseReach H m:ℕ):ℝ≥0∞)≤clusterRadius ω ∧ clusterVolume ω≤(V:ℕ∞)}≤
      (200000:ℝ)^G*(1/2:ℝ)^m*(siteLaw p).real (fullPlaneArm 0 H):=by
  have P:=finite_box_tail (m:=m) hp cap p (by norm_num:0≤(200000:ℝ)⁻¹) (by norm_num) tiny
  let η:ℝ:=(200000:ℝ)⁻¹
  have ep:0<η:=by norm_num [η]
  have pay:η^(m-G)≤(200000:ℝ)^G*η^m:=by
    have pow:η^(m-G)*η^G≤η^m:=by
      rw [←pow_add];apply pow_le_pow_of_le_one ep.le (by norm_num [η]);omega
    have div:η^(m-G)≤η^m/η^G:=(le_div_iff₀ (pow_pos ep _)).mpr pow
    simpa only [div_eq_mul_inv,η,inv_pow,inv_inv,mul_comm] using div
  have C:0≤(siteLaw p).real (fullPlaneArm 0 H):=measureReal_nonneg
  apply P.trans
  calc
    _ ≤ (82418:ℝ)^m*((siteLaw p).real (fullPlaneArm 0 H)*((200000:ℝ)^G*η^m)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay C) (by positivity)
    _ = (200000:ℝ)^G*((82418:ℝ)*η)^m*(siteLaw p).real (fullPlaneArm 0 H):=by rw [mul_pow];ring
    _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num [η]) (by norm_num [η]) m) (by positivity)) C
#print axioms finite_exponential_tail
end KiwiLean.R404.Triangular.Shape
