import KiwiLean.R404.Dec25CorridorPhysicalScales

/-! No independently selected reach or rate is needed for the rectangular
children of a latched corner. At each fixed coarsening there is a strictly
positive common gap, even though its size tends to zero during refinement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Set KiwiLean.R404.GPSRoom
open scoped Topology

theorem concrete_slot_rates (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    {B:ℝ}(bp:0 < B):
    ∀ᶠ m:ℕ in atTop,
      let a:=1/(m:ℝ)^9
      let b:=1/(m:ℝ)
      let c:=(b-a)/2
      0<c/2 ∧ Tendsto (fun n=>cellsAt (R n) a) atTop atTop ∧
        ∀ᶠ n in atTop,cellsAt (R n) a+cellsAt (R n) c≤cellsAt (R n) b+1 ∧
          cellsAt (R n) c≤2*cellsAt (R n) B ∧ c/2≤(cellsAt (R n) c:ℝ)/R n:=by
  filter_upwards [physical_rates bp (d:=1) (by norm_num)] with m rates
  let a:=1/(m:ℝ)^9
  let b:=1/(m:ℝ)
  let c:=(b-a)/2
  obtain ⟨ap,ab,bB,_⟩:=rates
  change 0<a at ap
  change a<b at ab
  change 4*b<B at bB
  have cp:0<c:=by dsimp only [c];linarith
  have aa:=cellsAt_scaled R rp inf ap.le
  have bb:=cellsAt_scaled R rp inf (ap.trans ab).le
  have cc:=cellsAt_scaled R rp inf cp.le
  have BB:=cellsAt_scaled R rp inf bp.le
  refine ⟨half_pos cp,tendsto_nat_floor_atTop.comp (inf.atTop_mul_const ap),?_⟩
  filter_upwards [(aa.add cc).eventually_lt bb (by dsimp only [c];linarith),
    cc.eventually_lt (BB.const_mul 2) (by dsimp only [c];linarith),
    cc.eventually_const_lt (half_lt_self cp)] with n x y z
  rw [←add_div] at x
  rw [←mul_div_assoc] at y
  have X:cellsAt (R n) a+cellsAt (R n) c<cellsAt (R n) b:=by
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp x
  have Y:cellsAt (R n) c<2*cellsAt (R n) B:=by
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp y
  exact ⟨X.le.trans (Nat.le_succ _),Y.le,z.le⟩

#print axioms concrete_slot_rates
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
