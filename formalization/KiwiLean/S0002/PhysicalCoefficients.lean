import KiwiLean.S0002.EuclideanFrame
import KiwiLean.S0002.EuclideanCircleJet
import KiwiLean.S0002.MovingFrameLinear
import KiwiLean.S0002.ActualGlobalCertificate
import KiwiLean.S0002.ScaledVariation

/-! Identify the true ambient linearization of the physical polynomial along
an arbitrarily chosen orthonormal circle with the signed normal forcing.
The normal coordinate is the actual orthogonal projection of the competing
curve, not an ansatz or a solution of a finite-dimensional Euler equation. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Set Spectral Jacobi StereographicFrame
open scoped InnerProductSpace Interval

def Triple.ePos (T : Triple) := orbitPoint T.e T.g
def Triple.eVel (T : Triple) := orbitVelocity T.e T.g
def Triple.aCoord (T : Triple) (u : ℝ→E) (t : ℝ) := ⟪u t-T.ePos t,T.ePos t⟫_ℝ
def Triple.bCoord (T : Triple) (u : ℝ→E) (t : ℝ) := ⟪u t-T.ePos t,T.eVel t⟫_ℝ
def Triple.cCoord (T : Triple) (u : ℝ→E) (t : ℝ) := ⟪u t-T.ePos t,T.n⟫_ℝ
def Triple.U (T : Triple) (t : ℝ) := fderiv ℝ fEuclidean (T.ePos t) (T.ePos t)
def Triple.V (T : Triple) (t : ℝ) := fderiv ℝ fEuclidean (T.eVel t) (T.eVel t)
def Triple.D (T : Triple) (t : ℝ) := fEuclidean (T.ePos t)-fEuclidean (T.eVel t)
def Triple.R (T : Triple) (t : ℝ) := -(fderiv ℝ fEuclidean (T.eVel t) (T.ePos t))
def Triple.A (T : Triple) := physicalA (xyz T.e) (xyz T.g) (xyz T.n)
def Triple.S (T : Triple) (t : ℝ) := T.A (t+π/2)

theorem Triple.cCoord_anti (T : Triple) (u : ℝ→E) (anti : Function.Antiperiodic u π) :
    Function.Antiperiodic (T.cCoord u) π := by
  intro t;dsimp [Triple.cCoord,Triple.ePos,orbitPoint]
  rw [anti,cos_add_pi,sin_add_pi,neg_smul,neg_smul]
  have E : -u t-(-(cos t • T.e)+ -(sin t • T.g))= -(u t-(cos t • T.e+sin t • T.g)) := by abel
  rw [E,inner_neg_left]

theorem Triple.signed_normal_lower (T : Triple) {ε : ℝ} (he : ε≠0) (u : ℝ→E)
    (anti : Function.Antiperiodic u π) (hc : AbsolutelyContinuousOnInterval (T.cCoord u) 0 period)
    (hd : MemLp (deriv (T.cCoord u)) 2 dμ) :
    ε^2*(π/6) ≤ ε^2*Q (physicalF (xyz T.e) (xyz T.g))+
        action (fun t ↦ ε*forcing T.A t) (T.cCoord u) (deriv (T.cCoord u)) := by
  have one (x : E) (x1 : ‖x‖=1) : dot (xyz x) (xyz x)=1 := by rw [←inner_as_dot,real_inner_self_eq_norm_sq,x1,one_pow]
  have lower := all_frames_q_ge_one_sixth (xyz T.e) (xyz T.g) (xyz T.n)
    (one _ T.e_unit) (one _ T.g_unit) (one _ T.n_unit)
    ((inner_as_dot ..).symm.trans T.eg) ((inner_as_dot ..).symm.trans T.en) ((inner_as_dot ..).symm.trans T.gn)
  have scalar := mul_le_mul_of_nonneg_left lower Real.pi_pos.le
  exact (mul_le_mul_of_nonneg_left (show π/6≤π*qStar (xyz T.e) (xyz T.g) (xyz T.n) by linarith only [scalar])
    (sq_nonneg ε)).trans (physical_scaled_lower _ _ _ he _ hc hd (T.cCoord_anti u anti))

theorem Triple.linearTerm_eq (T : Triple) (u : ℝ→E) (v : E) (t : ℝ) (hu : HasDerivAt u v t) :
    fderiv ℝ fEuclidean (T.ePos t) (u t-T.ePos t)-
      fderiv ℝ fEuclidean (T.eVel t) (v-T.eVel t) =
       linearTerm T.U T.V T.D T.R T.A T.S (T.aCoord u) (T.bCoord u) (T.cCoord u) t := by
  let e := T.ePos t
  let g := T.eVel t
  let L := fderiv ℝ fEuclidean e
  let M := fderiv ℝ fEuclidean g
  let a := T.aCoord u
  let b := T.bCoord u
  let c := T.cCoord u
  have w : u t-e=a t•e+b t•g+c t•T.n := (T.rotated t).decompose _
  have dw : v-g=(deriv a t-b t)•e+(a t+deriv b t)•g+deriv c t•T.n := T.displacement_derivative u v t hu
  have sf := (fEuclidean_smooth 1).differentiable (by decide)
  have contE := (sf e).hasFDerivAt.comp_hasDerivAt t (deriv_point T.e T.g t)
  have contG := (sf g).hasFDerivAt.comp_hasDerivAt t (deriv_velocity T.e T.g t)
  have dd : deriv T.D t=L g-M (-e) := (contE.sub contG).deriv
  have AA : T.A t=L T.n := actualA_point T.e T.g T.n t
  have SS : T.S t=M T.n := by dsimp [Triple.S,Triple.A];rw [actualA_point,shift_point];rfl
  change L (u t-e)-M (v-g)=a t*T.U t+b t*deriv T.D t+c t*T.A t+
    deriv a t*T.R t-(a t+deriv b t)*T.V t-deriv c t*T.S t
  rw [w,dw,dd,AA,SS];simp only [map_add,map_smul,map_neg,smul_eq_mul]
  change _ = a t*L e+b t*(L g- -M e)+c t*L T.n+deriv a t*(-M e)-(a t+deriv b t)*M g-deriv c t*M T.n
  ring

#print axioms Triple.cCoord_anti
#print axioms Triple.signed_normal_lower
#print axioms Triple.linearTerm_eq
end
end KiwiLean.S0002.PhysicalFourier
