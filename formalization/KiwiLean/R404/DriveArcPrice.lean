import KiwiLean.R404.DriveArcMark

/-! Local protection for a moving white endpoint. Every
cutoff between the mesh and a fixed small angular width is allowed. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

local notation "crit" => siteLaw critical

def Priced {V : Set Site} {D : Pointed V} (M : Mark D) (ε p : ℝ) :=
  ∀ d : ℝ, ε ≤ d → d ≤ 1/10000 → M.width ≤ d →
    (crit).real (breach (D.map '' ball 0 (1-3*d^(1/2:ℝ))) V M.white) ≤
      ringBudget p * d^(ringExponent p)

theorem priced {U : Set Site} {A β L ε p : ℝ} (P : Physical U A β L)
    (S : Scale ε (radius U) A β L) (diam : P.TileMesh) (rings : P.RingEstimate p)
    (pp : 0 < p) (pg : p < 1) (i : P.pos)
    (early : (P.view i).state.clock < log (radius U)/2) (M : Mark (P.maps i)) :
    Priced M ε p := by
  obtain ⟨le,tiny⟩ := P.early S (i:=i) (by linarith only [early])
  intro d low high stop
  have pos := S.fine.pos.trans_le low
  have small : localError A β (P.view i).sites ≤ d := by
    linarith only [tiny.le,S.fine.thin,S.fine.pos,low]
  have cut : 2*π-(2*π-M.width) ≤ d := by rwa [sub_sub_cancel]
  let g := (P.maps i).gauge (P.domains i).1 M.paint.arc (diam i le) small cut
  have top : √d ≤ 1/100 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [high]⟩)
  have block : Blocked (P.view i).sites g.coord (4*d) (√d) p := fun r lr hr =>
    rings i le r (by linarith only [small,lr,pos]) (hr.trans top)
  exact (g.breach_power pos (by linarith only [high]) pp pg block).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg pos.le _))

#print axioms priced

end Shadow

end
end KiwiLean.R404.Triangular.Drive
