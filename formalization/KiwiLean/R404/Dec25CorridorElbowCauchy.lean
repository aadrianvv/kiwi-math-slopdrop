import KiwiLean.R404.Dec25CorridorElbowCutPrice
import KiwiLean.R404.Dec25CorridorSeamBudget

/-! Any actual three-quarter leaf has a common limiting read once the two associated literal rectangle panels do. Cutoffs and signed ports can change with the mesh; no limit theorem for L-shaped clusters or boundary loops is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory Filter KiwiLean.R398.Arm
open KiwiLean.R404.GPSRoom
open scoped Classical Topology

theorem elbow_cauchy_from_rectangles {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsFiniteMeasure μ]
    {K:ℝ}(kp:0≤K)
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ))
    (g:ℕ→Ω→Config)(law:∀n,MeasurePreserving (g n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (U:ℕ→Rect)(c:ℕ→Site)(q:Quadrant)(P Q:ℕ→Set Site)(b:Bool)(A Ymax:ℕ){B:ℝ}(bp:0<B)
    (base:ℕ→ℕ→Bool→ℤ)(T:ℕ→ℕ→Bool→Finset ℤ)
    (nEdges:∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      ((T m n false).card+(T m n true).card+3)≤2*Ymax)
    (frames:∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      ElbowFrame (U n) (c n) q (T m n) (base m n) (cellsAt (R n) (1/(m:ℝ)^9))
        (cellsAt (R n) (1/(m:ℝ))) (cellsAt (R n) B) (A*m^9) (P n) (Q n))
    (child:∀ᶠ m:ℕ in atTop,∀j:Slot (Bool×Fin (A*m^9)),eventCauchy μ (fun n=>{x|
      let r:=cellsAt (R n) (1/(m:ℝ)^9)
      let h:=cellsAt (R n) (1/(m:ℝ))
      elbowBits (U n) (c n) q (T m n) (base m n) r h (3*(h+1)) (A*m^9) (P n) (Q n) b (g n x) j=true})):
    eventCauchy μ (fun n=>{x|across (elbowBaseDomain (U n) (c n) q∩openSites (sameColour b (g n x))) (P n) (Q n)}):=by
  obtain ⟨C,ξ,cp,xp,estimate⟩:=physical_elbow_price kp shell
  apply eventCauchy_approx
  intro ε ep
  have work:=choose_seam_mesh R rp inf A Ymax K C bp xp ep
  obtain ⟨m,w,edge,frame,kid⟩:=
    (work.and (nEdges.and (frames.and child))).exists
  let data (n:ℕ)(x:Ω):Slot (Bool×Fin (A*m^9))→Bool:=
    let r:=cellsAt (R n) (1/(m:ℝ)^9)
    let h:=cellsAt (R n) (1/(m:ℝ))
    elbowBits (U n) (c n) q (T m n) (base m n) r h (3*(h+1)) (A*m^9) (P n) (Q n) b (g n x)
  refine ⟨fun n=>{x|accepts (fun i:Bool×Fin (A*m^9)=>i.1) (data n x)},physical_bits_formula μ data kid,?_⟩
  filter_upwards [w,edge,frame] with n small ne f
  apply (estimate (law n) _ _ _ _ _ _ _ _ _ _ _ b f).trans
  apply le_trans _ small.le
  dsimp only [seamCost]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast ne

#print axioms elbow_cauchy_from_rectangles
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


