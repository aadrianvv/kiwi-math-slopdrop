import KiwiLean.R404.RingRoughBankExterior

/-! Both types of exterior query are recovered with their original
pruning. In particular a pruned pair contributes no rectangle prices. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k l : ℕ}

def start (r : ℕ → ℕ) (idx : GateIndex l) : Banks :=
  match idx.2 with
  | .inl i => row r i
  | .inr (.inl j) => row r j
  | .inr (.inr (i,_)) => row r i

def finish (r s t : ℕ → ℕ) (idx : GateIndex l) : Banks :=
  match idx.2 with
  | .inl _ => whole (fun n => s n + 1)
  | .inr (.inl _) => whole t
  | .inr (.inr (_,j)) => row r j

theorem start_exact (r : ℕ → ℕ) (idx : GateIndex l) (n : ℕ) :
    sites (start r idx) n = firstBank (r n) idx := by
  rcases idx with ⟨_,i | j | ⟨i,j⟩⟩ <;> exact sites_row ..

theorem finish_exact (r s t : ℕ → ℕ) (idx : GateIndex l) (n : ℕ) :
    sites (finish r s t idx) n = nextBank (r n) (s n) (t n) idx := by
  rcases idx with ⟨_,i | j | ⟨i,j⟩⟩
  · exact sites_whole (fun n => s n + 1) n
  · exact sites_whole t n
  exact sites_row ..

def shell (e γ δ a : ℝ) (y : Tuple k) (j : Fin k) (m : ℕ) (idx : GateIndex (32*m))
    (p : Bank k × Bank k) : Probe :=
  let f := fun n => points γ n y
  let c := fun n => f n j
  let s := thickness δ
  let t := fun n => microRadius e (meshRadius n)
  let r := gateWidth a m
  outsideProbe f s (remove (box c t) (box c s)) (move c (start r idx))
    (move c (finish r s t idx)) idx.1 p

theorem shell_exact (e γ δ a : ℝ) (y : Tuple k) (j : Fin k) (m : ℕ) (idx : GateIndex (32*m))
    (p : Bank k × Bank k) (ok : p.1 ≠ p.2) :
    (shell e γ δ a y j m idx p).read = shellSignal e γ δ a y j m idx p := by
  funext n
  simp only [shell,shellSignal,bareGate,ne_eq,ok,not_false_eq_true,true_and,outside_exact,target_exact,sites_remove,
    sites_box,sites_move,start_exact,finish_exact,Corridor.window,thickness]

def raster (γ δ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest) (p : Bank k × Bank k) :
    Probe :=
  outsideProbe (fun n => points γ n y) (thickness δ) (masked γ B T)
    (pixels T.left) (pixels T.right) true p

theorem raster_exact (γ δ : ℝ) (B : Finset Site) (y : Tuple k) (T : PixelTest)
    (p : Bank k × Bank k) (ok : rootQuery (rasterInc γ B y T) p.1 p.2) :
    (raster γ δ B y T p).read = rasterSignal γ δ B y T p := by
  funext n
  simp only [raster,rasterSignal,paintSignal,ok,true_and,outside_exact,target_paint,
    masked_exact,sites_pixels,thickness]

#print axioms shell_exact
#print axioms raster_exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
