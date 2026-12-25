import KiwiLean.R404.Dec25CorridorPhysicalCutPrice
import KiwiLean.R404.Dec25CorridorSeamBudget

/-! Anti-concentration, square counts or a joint conditional law are not
hypotheses of the parent-to-child implication. Four-arm gluing at
r/R≈m^-9 and h/R≈m^-1 prices a complete physical seam; for each fixed
m only ordinary crossing events in the two smaller rooms remain. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory Filter KiwiLean.R398.Arm
open KiwiLean.R404.GPSRoom
open scoped Classical Topology

theorem crossing_cauchy_from_children {Ω:Type}[MeasurableSpace Ω]{μ:Measure Ω}[IsFiniteMeasure μ]
    {K:ℝ}(kp:0≤K)
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ))
    (g:ℕ→Ω→Config)(law:∀n,MeasurePreserving (g n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (D P Q:ℕ→Set Site)(b:Bool)(A Ymax:ℕ){B:ℝ}(bp:0<B)
    (lo hi base:ℕ→ℕ→ℤ)(X Y:ℕ→ℕ→Finset ℤ)
    (nEdges:∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,(Y m n).card≤Ymax)
    (frames:∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      CutFrame (lo m n) (hi m n) (base m n) (cellsAt (R n) (1/(m:ℝ)^9))
        (cellsAt (R n) (1/(m:ℝ))) (cellsAt (R n) B) (A*m^9) (X m n) (Y m n) (D n) (P n) (Q n))
    (child:∀ᶠ m:ℕ in atTop,∀j:Slot (Bool×Fin (A*m^9)),eventCauchy μ (fun n=>{x|
      physicalBits (lo m n) (hi m n) (base m n) (cellsAt (R n) (1/(m:ℝ)^9))
        (A*m^9) (cellsAt (R n) (1/(m:ℝ))+1) (Y m n) (D n) (P n) (Q n) b (g n x) j=true})):
    eventCauchy μ (fun n=>{x|across (D n∩openSites (sameColour b (g n x))) (P n) (Q n)}):=by
  obtain ⟨C,ξ,cp,xp,estimate⟩:=physical_cut_price kp shell
  apply eventCauchy_approx
  intro ε ep
  have work:=choose_seam_mesh R rp inf A Ymax K C bp xp ep
  obtain ⟨m,w,edge,frame,kid⟩:=
    (work.and (nEdges.and (frames.and child))).exists
  let data (n:ℕ)(x:Ω):Slot (Bool×Fin (A*m^9))→Bool:=
    physicalBits (lo m n) (hi m n) (base m n) (cellsAt (R n) (1/(m:ℝ)^9))
      (A*m^9) (cellsAt (R n) (1/(m:ℝ))+1) (Y m n) (D n) (P n) (Q n) b (g n x)
  refine ⟨fun n=>{x|accepts (fun i:Bool×Fin (A*m^9)=>i.1) (data n x)},physical_bits_formula μ data kid,?_⟩
  filter_upwards [w,edge,frame] with n small ne f
  apply (estimate (law n) _ _ _ _ _ _ _ _ _ _ _ _ b f).trans
  apply le_trans _ small.le
  dsimp only [seamCost]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (show 2*(Y m n).card≤2*Ymax by omega)

#print axioms crossing_cauchy_from_children
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

