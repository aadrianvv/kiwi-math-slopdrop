import KiwiLean.R404.DriveSquareProbe

/-! Approximate the hit event by a continuous test of the
clearance. Its expected value has a limit independent of the mesh. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square

local notation "crit" => siteLaw critical

def vote (δ y : ℝ) := 1 - min 1 (y/δ)

theorem vote_unit {δ y : ℝ} (p : 0 < δ) (hy : 0 ≤ y) : vote δ y ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (min_le_left _ _),
    sub_le_self _ (le_min zero_le_one (div_nonneg hy p.le))⟩

theorem Probe.vote_limit {K : Set ℂ} (h : Probe K) {δ : ℝ} (p : 0 < δ) :
    ∃ L, Tendsto (fun n => ∫ ω, vote δ (margin K n ω) ∂crit) atTop (𝓝 L) := by
  obtain ⟨cont,_⟩ := radial_interior h.comp h.conn h.zero h.sub
  obtain ⟨g,f⟩ := clearance_images h.comp h.conn h.zero cont radial_zero (uniform_scaled h.comp h.sub)
  have c : Continuous (vote δ) := by unfold vote;fun_prop
  have test : DomainTest (vote δ ∘ clearance (radial '' K)) :=
    ⟨fun D => vote_unit p (g.unit D).1,fun A D ker => (c.tendsto _).comp (g.kernel A D ker)⟩
  have vary : VariableTest (fun n => vote δ ∘ clearance (scaled n '' K))
      (vote δ ∘ clearance (radial '' K)) :=
    ⟨fun n D => vote_unit p (f.unit n D).1,
      fun i hi A D ker => (c.tendsto _).comp (f.kernel i hi A D ker)⟩
  obtain ⟨L,hL⟩ := universal_core test
  let D := fun n => (⟨charts n,1,norm_one⟩ : Pointed (sites n))
  refine ⟨L,(hL sites domain radius_big D _ vary).congr ?_⟩
  intro n
  have eq : (D n).relative = (charts n).project := by
    funext x
    simp [Pointed.relative,D]
  simp only [coreMean,eq,Function.comp_apply,margin]

theorem local_set {E : Set Config} {n : ℕ} (loc : ∀ ω ν : Config,
    (∀ x ∈ sites n, ω x = ν x) → (ω ∈ E ↔ ν ∈ E)) : MeasurableSet E := by
  let f := fun ω => decide (ω ∈ E)
  have mf : Measurable f := finite_local_measurable (domain n).1
    (fun ω ν he => by simp only [f,loc ω ν he])
  have eq : E = f ⁻¹' {true} := by ext ω;simp [f]
  rw [eq]
  exact mf (measurableSet_singleton _)

theorem hit_measurable (K : Set ℂ) (n : ℕ) : MeasurableSet (hit K n) := by
  apply local_set (n:=n)
  intro ω ν he
  simp only [hit,mem_ofPred_eq,wired_local he]

theorem near_measurable (K : Set ℂ) (a : ℝ) (n : ℕ) : MeasurableSet (nearHit K a n) := by
  apply local_set (n:=n)
  intro ω ν he
  simp only [nearHit,mem_ofPred_eq,wired_local he]

#print axioms Probe.vote_limit

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
