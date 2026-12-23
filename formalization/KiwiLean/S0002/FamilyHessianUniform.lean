import KiwiLean.S0002.FamilyHessianZero
/-! Compactness in all three parameters yields the same ε for every normal
basepoint, tangent direction, and interpolation shape. -/
namespace KiwiLean.S0002.FamilyHessian
open KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter Metric NormedSpace
open scoped Topology InnerProductSpace ContDiff
variable (G : ℝ×E→ℝ) (hG : ContDiff ℝ 2 G)
include hG in
/-- Every oriented unit basepoint and every oriented Euclidean unit tangent
(in fact every unit ambient vector) shares the same ε-neighborhood. -/
theorem energy_uniform_strong : ∀ᶠ ε : ℝ in 𝓝 0,∀s∈Icc (0:ℝ) 1,∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t : ℝ ↦ energyAt G ε s (linePoint u v t))) 0 := by
  let B := sphere (0:E) 1
  let K := Icc (0:ℝ) 1 ×ˢ (B ×ˢ B)
  let U := interior {p : GaugeParameters | (1/2:ℝ)<hess G p}
  have compact : IsCompact K := isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have incl : ({0}:Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨ε,s,u,v⟩ ⟨h0,_,hu,hv⟩
    have eu : ‖u‖=1 := by simpa [B,mem_sphere,dist_zero_right] using hu
    have ev : ‖v‖=1 := by simpa [B,mem_sphere,dist_zero_right] using hv
    have nz : u≠0 := by intro H;simp [H] at eu
    obtain rfl : ε=0 := h0
    apply mem_interior_iff_mem_nhds.mpr
    have hh : (1/2:ℝ)<hess G (0,s,u,v) := by rw [zero_hessian G hG s u v nz,ev];norm_num
    exact Filter.Tendsto.eventually_const_lt hh (physical_hessian_cont G hG (p:=(0,s,u,v)) nz)
  obtain ⟨I,J,oI,_,i0,jK,inside⟩ := generalized_tube_lemma isCompact_singleton compact isOpen_interior incl
  filter_upwards [oI.mem_nhds (i0 (mem_singleton _))] with ε hε
  intro s hs u hu v hv
  have nz : u≠0 := by intro h;simp [h] at hu
  rw [←hess_actual G hG _ _ _ _ nz]
  have uv : (s,u,v)∈K := ⟨hs,by simpa [B,mem_sphere,dist_zero_right] using hu,
      by simpa [B,mem_sphere,dist_zero_right] using hv⟩
  have hI : (ε,s,u,v)∈interior {p : GaugeParameters | (1/2:ℝ)<hess G p} := inside ⟨hε,jK uv⟩
  exact interior_subset (s:={p : GaugeParameters | (1/2:ℝ)<hess G p}) hI


#print axioms energy_uniform_strong
end
end KiwiLean.S0002.FamilyHessian
