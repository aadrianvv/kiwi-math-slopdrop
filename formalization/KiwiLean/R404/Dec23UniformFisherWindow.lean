import KiwiLean.R404.Dec23FisherShortJoint
import KiwiLean.R404.Dec23FisherWideJoint
import KiwiLean.R404.Dec23PhysicalFourBoxBudget
/-! Standard finite-volume Fisher geometry under actual common Bernoulli
priors. Two independent kernel proofs of finite budgets and circuit widening. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

/-- Only one prefactor (native R398), plus a single genuine sharp
near-critical four-arm estimate. No endpoint or triple bound is assumed. -/
theorem joint_geometry_from_disk_limit_and_four {c Λ K b:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (Λ0:0≤Λ) (K1:1≤K) (bp:0<b) (input:UniformFourBoxWindow Λ K):
    ∃a q k U:ℝ,JointFisherGeometry Λ b a q k U := by
  obtain ⟨v,δ,k,U,V,vp,δp,kp,Up,V1,raw⟩:=short_joint_of_raw_four hc lim envelope Λ0 K1 input
  exact joint_geometry_of_short_budget Λ0 bp vp δp kp Up V1 raw

theorem joint_geometry_from_uniform_four_boxes {c η Λ K b:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (K1:1≤K) (bp:0<b) (input:UniformFourBoxWindow Λ K):
    ∃a q k U:ℝ,JointFisherGeometry Λ b a q k U:=
  joint_geometry_from_disk_limit_and_four hc (disk.limit hη) (criticalEnvelope_of_disk hc hη disk) Λ0 K1 bp input

#print axioms joint_geometry_from_uniform_four_boxes
end KiwiLean.R404.Triangular
