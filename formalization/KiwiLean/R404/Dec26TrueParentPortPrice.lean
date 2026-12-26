import KiwiLean.R404.Dec26NestedFeePorts
import KiwiLean.R404.Dec26LinearAlignedBoardEdit
/-! The true two-terminal RSW price supplies BOTH the signed parent
aperture and the microscopic rail costs at once. The parent modulus is
chosen before the fine mesh and the interior chart refinement. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology
noncomputable section

theorem moved_zero (D:Rect):movedBoard D 0=D:=by cases D;simp [movedBoard]
theorem original_parent_from_port_price {D P Q:Rect}(vp:validRect P)(vq:validRect Q)
    (pin:P.inside D)(qin:Q.inside D)(dis:Disjoint P.sites Q.sites)
    (micro:∀w:ℕ,∀δ:ℝ,0<δ→∃q:ℕ,0<q ∧ ∀ᶠ n:ℕ in atTop,∀e:ℕ,e*q≤n→
        boundedPortFee (siteLaw critical) (n*w) n e δ):
    ∀ε:ℝ,0<ε→∀ᶠ s:ℕ in atTop,∀t:ℕ,2≤t→∀ᶠ n:ℕ in atTop,
        (siteLaw critical).real (baseLoss D P Q s t n)<ε:=by
  intro ε ep
  obtain ⟨B,_,bound⟩:=some_coord_bound D
  obtain ⟨q,_,fee⟩:=micro (4*B+2) ε ep
  obtain ⟨N,ok⟩:=eventually_atTop.mp fee
  filter_upwards [eventually_ge_atTop (max 2 q)] with s big
  intro t half
  let k:=baseMag (27*s) t
  have sp:0<s:=by omega
  have tp:0<t:=by omega
  have kp:0<k:=by dsimp only [k,baseMag];positivity
  filter_upwards [eventually_ge_atTop N] with n nh
  have positive:=Nat.le_mul_of_pos_left n kp
  let m:=k*n
  let e:=27*(n*t^9)
  have size:e*q≤m:=by
    calc e*q≤e*(2*s):=Nat.mul_le_mul_left e (by omega)
         _=m:=by dsimp only [m,k,e,baseMag];ring
  have src:FeePorts (Frame.scaleRect D m) (Frame.scaleRect P m) (Frame.scaleRect Q m) m (m*(4*B+2)):=by
    simpa only [moved_zero] using nested_source_ports (m:=m) (0:Site) bound vp vq pin qin dis
  exact src.cost (ok m (nh.trans positive) e size)
#print axioms original_parent_from_port_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

