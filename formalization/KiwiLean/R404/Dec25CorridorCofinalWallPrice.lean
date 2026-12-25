import KiwiLean.R404.Dec25CorridorCalibratedSide
import KiwiLean.R404.Dec25CorridorWallScales

/-! Vanishing error for a literal straight lattice bank. First choose a
macroscopic endpoint collar from the one-arm bound. Only then choose a
separate arbitrarily strong three-arm side tolerance. No quantitative
relation between the two scale moduli is assumed. The aperture and the
mesh tend to zero in that order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Classical Topology

theorem physical_side_vanish (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (A:ℕ){ε B:ℝ}(ep:0 < ε)(bp:0 < B):
    ∃τ:ℝ,0 < τ ∧ τ < B ∧ ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      let r:=cellsAt (R n) (1/(m:ℝ));let t:=cellsAt (R n) τ;let H:=cellsAt (R n) B
      ∀{l h k:ℤ}(D P:Set Site),h<l+((A*m*r:ℕ):ℤ) →
        (∀z:Site,l≤z.1→z.1≤h→k≤z.2→z.2≤k+((t:ℤ)+2)→z∈D) →
        (∀a∈P,∀x:ℤ,l≤x→x≤h→a∉boxAround (x,k) (t+2)) →
        (∀a∈P,a∉boxAround (l,k) H ∧ a∉boxAround (h,k) H) →
        (siteLaw critical).real {u | ∃ b:Bool,
          ¬(across (D∩{z|u z=b}) P (aboveStrip l h k r) ↔
            across (D∩{z|u z=b}) P (flatSide l h k))} < ε:=by
  obtain ⟨M,_,z⟩:=calibrated_side_budget (β:=ε/8) (by linarith)
  obtain ⟨τ,α,tp,lt,ap,geom⟩:=choose_wall_scales A ep bp M
  obtain ⟨K,N,_,_,side⟩:=z ap
  refine ⟨τ,tp,lt,?_⟩
  filter_upwards [geom K,eventually_gt_atTop (0:ℕ)] with m h pos
  have d:0<1/(m:ℝ):=by positivity
  filter_upwards [side_integer_budget R rp inf d tp bp K N M (A*m) h.1 h.2.1 h.2.2] with n good
  dsimp only
  intro l hi k D P len rectangle far ends
  exact (side D P len good.1 good.2.1 good.2.2.1 good.2.2.2.1 rectangle far ends).trans_lt good.2.2.2.2

#print axioms physical_side_vanish
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

