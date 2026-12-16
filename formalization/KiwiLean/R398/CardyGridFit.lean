import KiwiLean.R398.CardyGridFaceError

/-!
# Supplying the local affine cells and mesoscopic circle fit

The interpolation and its measurable anti-slope are actual functions
of the lattice primitive. Their estimates use just the finite curl
identity and local variation of the mid-edge data.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


variable {V : Set Site} {D : Pointed V} {ξ K : ℝ} {w u : ℂ}
  {F : ℂ → ℂ} {P : Site → ℂ} {a x y : Site}

theorem allowance_le {m : ℝ} (q : Budget ξ m) (kp : 0 ≤ K) :
    allowance ξ K m + allowance ξ K m ≤
      sample ξ m * (160*K*(sample ξ m/physical ξ m)^ξ) := by
  have sp := (show (0:ℝ) < 100 by norm_num).trans_le q.sample_large
  have dp := q.depth_pos
  have ten := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10) q.sub).trans_eq
    (Real.rpow_one _)
  rw [allowance,mul_div_assoc,mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ 8*sample ξ m * (K*(10 * (sample ξ m/physical ξ m)^ξ)) +
        8*sample ξ m * (K*(10 * (sample ξ m/physical ξ m)^ξ)) := by gcongr
    _ = _ := by ring

theorem Integrates.fit (p : Integrates V F P) (dom : Domain V)
    (q : Budget ξ (radius V)) (ctrl : InteriorControl V F ξ K) (kp : 0 ≤ K)
    (hz : w ∈ zone D ξ) (hu : AtTile V w u)
    {z : ℂ} (zy : z ∈ zone D ξ) (nz : dist z w ≤ sample ξ (radius V)) :
    ‖interp dom P z-interp dom P w-(z-w)*F u‖ ≤
      sample ξ (radius V)*(160*K*(sample ξ (radius V)/physical ξ (radius V))^ξ) := by
  have mid := hu.mid
  obtain ⟨a,_,hit,b,_,e,rfl⟩ := hu
  have near := midpoint_near e (tile_bound hit)
  have f {t : ℂ} := p.face_error (z := t) dom q ctrl kp hz mid near (tile_bound hit)
  let c := F (middle a b)
  have eq : interp dom P z-interp dom P w-(z-w)*c =
      (interp dom P z-z*c-residual P c a)-(interp dom P w-w*c-residual P c a) := by ring
  change ‖interp dom P z-interp dom P w-(z-w)*c‖ ≤ _
  rw [eq]
  exact (norm_sub_le _ _).trans ((add_le_add (f zy nz)
    (f hz (by rw [dist_self];linarith only [q.sample_large]))).trans (allowance_le q kp))

theorem Integrates.cells (p : Integrates V F P) (dom : Domain V) (D : Pointed V)
    (q : Budget ξ (radius V)) (ctrl : InteriorControl V F ξ K) (kp : 0 ≤ K) :
    Cells D ξ (10*K) (160*K) F (interp dom P) (density D ξ dom P) := by
  refine ⟨(interp_cont dom P).continuousOn,density_measurable D dom P q,
    ⟨Set.range center,Set.countable_range _,local_cells D dom P q⟩,
    fun _ h => density_off dom P h,p.density_bound dom q ctrl kp D,?_⟩
  intro w hw u e y hy
  have le := (mem_sphere.mp hy).le
  exact p.fit dom q ctrl kp (spot_zone D q hw) e (spot_circle D q hw le) le

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
