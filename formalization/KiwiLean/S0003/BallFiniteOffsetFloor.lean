import KiwiLean.S0003.BallPolarCapacity
import KiwiLean.S0003.OffsetBallUnion
import Mathlib.Topology.Order.Lattice
/-! Genuine finite-union, first-order lower for the microscopic target in
the Brownian proof. Multiple coincident offsets and a shrunk detector are
allowed; no disjointness and no postulated first variation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_offset_union_tangent {ι:Type*} (S:Finset ι) (hS:S.Nonempty) (Y:ι→H)
    (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β) (dim:Module.finrank ℝ H=β+2)
    {ζ δ B:ℝ} (z0:0≤ζ) (d0:0≤δ) (shr:ζ*δ≤1/4) (off:δ*B≤1/8)
    (bd:∀i∈S,‖Y i‖≤B):
    (β:ℝ)/2*(μ.toSphere.real univ+(β:ℝ)*δ*
      (∫θ:sphere (0:H) 1,(S.sup' hS (fun i=>⟪θ.val,Y i⟫))-ζ ∂μ.toSphere)-
      (β:ℝ)*(2*B^2*δ^2)*μ.toSphere.real univ) ≤
      smoothCapacity μ (⋃i∈S,closedBall (δ • Y i) (1-ζ*δ)) :=by
  classical
  let A:=⋃i∈S,closedBall (δ • Y i) (1-ζ*δ)
  let a:=fun θ:sphere (0:H) 1=>S.sup' hS (fun i=>⟪θ.val,Y i⟫)
  let f:=fun θ:sphere (0:H) 1=>a θ-ζ
  let R:=fun θ:sphere (0:H) 1=>1+δ*f θ-2*B^2*δ^2
  have B0:0≤B:=by obtain ⟨i,hi⟩:=hS;exact (norm_nonneg _).trans (bd i hi)
  have db0:0≤δ*B:=mul_nonneg d0 B0
  have capErr:2*B^2*δ^2≤1/32:=by
    have le: (δ*B)^2≤(1/8:ℝ)^2:=(sq_le_sq₀ db0 (by norm_num)).mpr off
    nlinarith only [le]
  have zpos:=mul_nonneg z0 d0
  have ac:Continuous a:=by
    unfold a
    apply Continuous.finset_sup'_apply hS
    intro i _
    exact continuous_subtype_val.inner continuous_const
  have fc:Continuous f:=ac.sub continuous_const
  have rc:Continuous R:=by unfold R;fun_prop
  have unit (θ:sphere (0:H) 1):‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
  have ab (θ:sphere (0:H) 1): |a θ|≤B:=by
    obtain ⟨i,hi,hie⟩:=Finset.exists_mem_eq_sup' hS (fun i=>⟪θ.val,Y i⟫)
    have h:=abs_real_inner_le_norm θ.val (Y i)
    rw [unit θ,one_mul] at h
    change |S.sup' hS _|≤B
    rw [hie]
    exact h.trans (bd i hi)
  have pos (θ:sphere (0:H) 1):0<R θ:=by
    have h:=mul_le_mul_of_nonneg_left (abs_le.mp (ab θ)).1 d0
    dsimp only [R,f];nlinarith only [shr,off,capErr,h]
  have bound (θ:sphere (0:H) 1):R θ≤50:=by
    have h:=mul_le_mul_of_nonneg_left (abs_le.mp (ab θ)).2 d0
    dsimp only [R,f]
    nlinarith only [zpos,off,h,mul_nonneg (sq_nonneg B) (sq_nonneg δ)]
  have bounded:A⊆closedBall (0:H) 2:=by
    rintro x hx
    obtain ⟨i,hi,h⟩:=mem_iUnion₂.mp hx
    have t:=dist_triangle x (δ • Y i) 0
    rw [dist_zero_right (δ • Y i),norm_smul,Real.norm_eq_abs,abs_of_nonneg d0] at t
    change dist x 0≤2
    linarith only [t,Metric.mem_closedBall.mp h,off,mul_le_mul_of_nonneg_left (bd i hi) d0,zpos]
  have star (θ:sphere (0:H) 1):R θ • θ.val∈A:=by
    have g:=union_microscopic_radial S hS Y θ.val (unit θ) ζ δ B d0 bd (by linarith) (by linarith)
    have lo:= (abs_le.mp g).1
    have l:R θ≤ S.sup' hS (fun i=>rayExtent (1-ζ*δ) δ θ.val (Y i)):=by
      dsimp only [R,f,a];linarith only [lo]
    obtain ⟨i,hi,h⟩:=(union_ray_read S hS Y θ.val (unit θ) (1-ζ*δ) δ B (R θ)
      (by linarith) d0 bd (by linarith) (pos θ).le).mpr l
    exact mem_iUnion₂.mpr ⟨i,hi,by simpa only [Metric.mem_closedBall,dist_eq_norm] using h⟩
  exact actual_star_capacity_tangent μ β bp dim A (by norm_num : (0:ℝ)<2) bounded
    R f rc fc pos bound (fun _=>le_rfl) star

#print axioms actual_offset_union_tangent
end KiwiLean.S0003
