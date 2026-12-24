import KiwiLean.R404.Dec24GPSSpatialJointArmPrice
import KiwiLean.R404.Dec24GPSParticleBuffers

/-! A single summable kernel dominates the coarse/coarse contribution,
including touching or overlapping boxes. Its constant is independent of
mesh, block width, location and outer aperture. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

private theorem stretched_price {a M C r z : ℝ} (ap : 0≤a) (zp : 0<z) (rp : 0<r) (cp : 0<C)
    (env : diskProb r≤M*r^(-a)) (scale : z≤C*r) : diskProb r*z^a≤M*C^a := by
  have cmp:=Real.rpow_le_rpow zp.le scale ap
  calc diskProb r*z^a ≤ (M*r^(-a))*((C*r)^a) :=
        mul_le_mul env cmp (Real.rpow_nonneg zp.le _) (measureReal_nonneg.trans env)
       _ = _ := by
         rw [Real.mul_rpow cp.le rp.le,Real.rpow_neg rp.le]
         field_simp [(Real.rpow_pos_of_pos rp a).ne']

private theorem unscale_pair {v M z a : ℝ} (zp : 0<z) (h : v*(z^a*z^a)≤M) :
    v≤M*z^(-(2*a)) := by
  rw [Real.rpow_neg zp.le,←div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos zp _)).mpr
  rw [two_mul a,Real.rpow_add zp];exact h

theorem global_coarse_pair_kernel {c p d0 : ℝ} (rs : AttachmentRSW p) (pos : 0<d0)
    (sharp : Tendsto (fun r : ℝ=>r^armExponent*diskProb r) atTop (𝓝 d0)) :
    ∃ C : ℝ, 0<C ∧ ∀ {o : ℂ} {B : ℝ} (x y : AreaProbe c (gpsCenterDisk o B)),
      dist (center x.site) o≤B/4 → dist (center y.site) o≤B/4 → y.scale=x.scale →
      x.arm*y.arm*(siteLaw critical).real (x.boxHit∩y.boxHit)≤
        C*(1+(latticeDist x.site y.site:ℝ))^(-(2*armExponent)) := by
  have ap : 0≤armExponent:=by norm_num [armExponent]
  obtain ⟨_,M,_,mp,env⟩:=single_disk_regular_envelope ap pos sharp
  obtain ⟨C,cp,farPrice⟩:=coarse_joint_separation_arm (c:=c) rs pos sharp
  let A:=M*(30001:ℝ)^armExponent
  let H:=M*(34:ℝ)^armExponent
  have a0:0<A:=mul_pos mp (Real.rpow_pos_of_pos (by norm_num) _)
  have h0:0<H:=mul_pos mp (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨max (A*A) (C*(H*H)),(mul_pos a0 a0).trans_le (le_max_left _ _),?_⟩
  intro o B x y sx sy same
  let n:=(latticeDist x.site y.site:ℝ)
  let z:=1+n
  let F:=(siteLaw critical).real (x.boxHit∩y.boxHit)
  have n0 : 0≤n:=Nat.cast_nonneg _
  have zp : 0<z:=by dsimp only [z];linarith
  have Z:=Real.rpow_pos_of_pos zp armExponent
  apply unscale_pair zp
  by_cases near : n≤30000*x.scale
  · have cx : z≤30001*(49*x.scale) := by dsimp only [z];linarith only [near,x.scale_pos]
    have X : x.arm*z^armExponent ≤ A := stretched_price ap zp (by linarith only [x.scale_pos]) (by norm_num)
       (env (r:=49*x.scale) (by linarith only [x.scale_pos])).2 cx
    have same_arm : y.arm=x.arm:=by simp only [AreaProbe.arm,same]
    have v : x.arm*y.arm*F≤x.arm*x.arm := by
      rw [same_arm]
      exact mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_le_one
    apply le_trans _ (le_max_left _ _)
    calc _ ≤ (x.arm*x.arm)*(z^armExponent*z^armExponent) := mul_le_mul_of_nonneg_right v (mul_nonneg Z.le Z.le)
         _ = (x.arm*z^armExponent)*(x.arm*z^armExponent) := by ring
         _ ≤ A*A := mul_le_mul X X (mul_nonneg measureReal_nonneg Z.le) a0.le
  · have far : 30000*x.scale<n := lt_of_not_ge near
    obtain ⟨rx,ry,ux,uy,sep⟩:=separated_buffer_by_actual_particles x y sx sy same far
    have Fp := farPrice x y rx ry ux uy sep
    let r:=n/16-1
    have r1:1≤r:=by dsimp only [r];linarith only [far,x.scale_pos]
    have cf:z≤34*r:=by dsimp only [z,r];linarith only [far,x.scale_pos]
    have X : diskProb r*z^armExponent≤H := stretched_price ap zp (zero_lt_one.trans_le r1) (by norm_num)
        (env r1).2 cf
    change x.arm*y.arm*F≤C*(diskProb r*diskProb r) at Fp
    apply le_trans _ (le_max_right _ _)
    calc _ ≤ (C*(diskProb r*diskProb r))*(z^armExponent*z^armExponent) :=
           mul_le_mul_of_nonneg_right Fp (mul_nonneg Z.le Z.le)
         _ = C*((diskProb r*z^armExponent)*(diskProb r*z^armExponent)) := by ring
         _ ≤ C*(H*H) := mul_le_mul_of_nonneg_left (mul_le_mul X X (mul_nonneg measureReal_nonneg Z.le) h0.le) cp.le

#print axioms global_coarse_pair_kernel
end KiwiLean.R404.GPSOccupation
end
