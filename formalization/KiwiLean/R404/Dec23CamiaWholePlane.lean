import KiwiLean.R404.Dec23CamiaDiskNormalization
import KiwiLean.R404.TriangularSpatialRounding

/-! Camia, arXiv:2203.08167, Theorem 1.1: only its ordinary WHOLE-PLANE
critical connectivity is used; not an arm-conditioned theorem, not a
moment or a tail theorem. We take the special case of the origin plus
sites approximating distinct points in the actual triangular lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function KiwiLean.R398.Arm
open scoped ENNReal Topology

def camiaArmFactor (R:ℝ):ℝ:=(siteLaw critical).real (camiaCircleArm R)

def CamiaWholePlaneMultipoints:Prop:=∀m:ℕ,0<m→∀(y:Fin m→ℝ×ℝ),Injective (Fin.cons (0:ℝ×ℝ) y)→
    ∃A:ℝ,Tendsto (fun R:ℝ=>(siteLaw critical).real (jointOrigin (Fin.cons (0:Site) (fun i=>latticeFloorSite R (y i))))/
      (camiaArmFactor R)^(m+1)) atTop (𝓝 A)

theorem camia_point_power {c:ℝ} (hc:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c))
    (raw:CamiaWholePlaneMultipoints) {m:ℕ} (hm:0<m) (y:Fin m→ℝ×ℝ) (hy:Injective (Fin.cons (0:ℝ×ℝ) y)):
    ∃A:ℝ,Tendsto (fun R:ℝ=>R^(armExponent*((m+1:ℕ):ℝ))*(siteLaw critical).real
      (jointOrigin (Fin.cons (0:Site) (fun i=>latticeFloorSite R (y i))))) atTop (𝓝 A):=by
  obtain ⟨A,H⟩:=raw m hm y hy
  have den:Tendsto (fun R:ℝ=>R^armExponent*camiaArmFactor R) atTop (𝓝 c):=camia_hex_disk_prefactor lim
  refine ⟨c^(m+1)*A,((den.pow (m+1)).mul H).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),den.eventually_gt_const hc] with R rp pp
  have non:camiaArmFactor R≠0:=fun z=>by rw [z,mul_zero] at pp;exact pp.false
  rw [Real.rpow_mul rp.le,Real.rpow_natCast,mul_pow]
  field_simp [non]

#print axioms camia_point_power
end KiwiLean.R404.Triangular.RecordCross
end
