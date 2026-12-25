import KiwiLean.R404.Dec25CorridorElbowCutPrice
import KiwiLean.R404.Dec25CorridorLatchedScale
import KiwiLean.R404.Dec25CorridorPhysicalScales

/-! Every nondegenerate three-quadrant leaf with positive terminal
separation admits latched frames at all sufficiently fine mesh pairs.
The limiting reflex level MAY coincide with any number of port levels;
the displacement performed after choosing the error tolerance handles it. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Real Set
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def signAxis (q:Quadrant)(b:Bool):Bool:=if b then q.2 else q.1

theorem displaced_elbow_level (c:Site)(q:Quadrant)(r:ℕ)(v:Bool):
    displacedLevel (axisCoord v c) (signAxis q v) r=elbowLevels c q r v:=by
  rcases q with ⟨e,f⟩
  cases v <;> cases e <;> cases f <;> rfl

theorem cofinal_elbow_frames {I:Bool→Type*}[∀b,Fintype (I b)]
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (U:ℕ→Rect)(c:ℕ→Site)(z:Bool→ℝ)(q:Quadrant)(P Q:ℕ→Set Site)
    (x:ℕ→∀b:Bool,I b→ℤ)(v:∀b:Bool,I b→ℝ)
    (levels:∀b j,Tendsto (fun n=>(x n b j:ℝ)/R n) atTop (𝓝 (v b j)))
    (reflex:∀b,Tendsto (fun n=>(axisCoord b (c n):ℝ)/R n) atTop (𝓝 (z b)))
    {a b B:ℝ}(bp:0 < B)(A:ℕ)(span:b < a-1+(A:ℝ))
    (fixed:∀ᶠ n in atTop,let T:=fun e=>Finset.univ.image (x n e)
      FixedBy (T false) (T true) (elbowBaseDomain (U n) (c n) q) ∧
      FixedBy (T false) (T true) (P n) ∧ FixedBy (T false) (T true) (Q n))
    (bounds:∀ᶠ n in atTop,∀e w,w∈(U n).sites→
      a≤(axisCoord e w:ℝ)/R n ∧ (axisCoord e w:ℝ)/R n≤b)
    (sep:∀ᶠ n in atTop,∀p∈P n,∀q∈Q n,2*B < (latticeDist p q:ℝ)/R n):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      ElbowFrame (U n) (c n) q (fun e=>Finset.univ.image (x n e)) (fun _=>⌊(a-1)*R n⌋)
        (cellsAt (R n) (1/(m:ℝ)^9)) (cellsAt (R n) (1/(m:ℝ))) (cellsAt (R n) B)
        (A*m^9) (P n) (Q n):=by
  have clear (e:Bool):=displaced_clear R rp inf (fun n=>x n e) (v e) (levels e)
    (fun n=>axisCoord e (c n)) (z e) (reflex e) (signAxis q e)
  filter_upwards [clear false,clear true,physical_rates bp (d:=1) (by norm_num),
    eventually_gt_atTop (0:ℕ)] with m h0 h1 rates positive
  filter_upwards [h0,h1,fixed,bounds,sep,physical_row_span R rp inf a b A m positive span,
    ordered_scales R rp inf rates.1 rates.2.1 rates.2.2.1] with n gl gu sets room separated row sizes
  refine ⟨sizes.2.1,sizes.1,by have f:=sizes.2.2.1;omega,sizes.2.2.2.1,
    sets.1,sets.2.1,sets.2.2,?_,?_,phys_bank_gap (rp n) bp.le separated⟩
  · intro j
    rw [←displaced_elbow_level]
    cases j
    · exact gl
    exact gu
  intro j w hw
  exact row _ (room (!j) w hw).1 (room (!j) w hw).2

#print axioms cofinal_elbow_frames
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
