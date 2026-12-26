import KiwiLean.R404.Dec26GenuineCoreMargins
import KiwiLean.R404.Dec26TrueReadPrices
import KiwiLean.R404.Dec26PrimitiveSegmentRooms
/-! Remove empty/point cells from the ordinary one-colour inventory.
A genuine clipped point-to-segment path needs a macroscopic original
arm, not a new continuum observable. Its entire joint cylinder with
any other tests costs at most this single unconditional arm. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open scoped Classical Topology
noncomputable section

def fullLine (U:Rect):Prop:=(U.xlo=U.xhi ∧ U.ylo<U.yhi) ∨ (U.ylo=U.yhi ∧ U.xlo<U.xhi)
def whiteEvent (V P Q:Rect)(n:ℕ):Set Config:=
  {ω|SingleMove.linkRead (Frame.scaleRect V n) (Frame.scaleRect P n) (Frame.scaleRect Q n) true ω}

theorem scaled_site_valid {P:Rect}{n:ℕ}(np:0<n){a:Site}(mem:a∈(Frame.scaleRect P n).sites):validRect P:=by
  have pos:0<(n:ℤ):=by exact_mod_cast np
  exact ⟨le_of_mul_le_mul_right (mem.1.trans mem.2.1) pos,le_of_mul_le_mul_right (mem.2.2.1.trans mem.2.2.2) pos⟩

theorem point_requires_original_arm (V P Q:Rect)(flat:lineLike P)(short:¬fullLine P)
    (off:Disjoint P.sites Q.sites){n:ℕ}(np:0<n):
    whiteEvent V P Q n ⊆ cornerLoss (magnify n (P.xlo,P.ylo)) 20 (n-1):=by
  rintro ω ⟨a,ma,b,mb,w⟩
  have pv:=scaled_site_valid np ma
  have qv:=scaled_site_valid np mb
  have point:P.xlo=P.xhi ∧ P.ylo=P.yhi:=by unfold validRect at pv;unfold lineLike at flat;unfold fullLine at short;omega
  have eq:a=magnify n (P.xlo,P.ylo):=by
    obtain ⟨x,u,y,v⟩:=ma
    change P.xlo*n≤a.1 at x
    change a.1≤P.xhi*n at u
    change P.ylo*n≤a.2 at y
    change a.2≤P.yhi*n at v
    change a=(P.xlo*n,P.ylo*n)
    exact Prod.ext (le_antisymm (u.trans_eq (by rw [point.1])) x) (le_antisymm (v.trans_eq (by rw [point.2])) y)
  have far:=integral_terminal_gap pv qv off ma mb
  refine ⟨a,?_,b,?_,w.mono inter_subset_right⟩
  · rw [eq]
    exact (show latticeDist _ _≤20 by rw [latticeDist_self];omega)
  intro h
  change latticeDist _ b≤n-1 at h
  rw [←eq] at h
  omega

theorem white_point_tiny (V P Q:Rect)(flat:lineLike P)(short:¬fullLine P)(off:Disjoint P.sites Q.sites)
    (μ:Measure Config)[IsFiniteMeasure μ]
    (one:∀c:ℕ→Site,Tendsto (fun n=>μ.real (cornerLoss (c n) 20 (n-1))) atTop (𝓝 0)):
    Tendsto (fun n=>μ.real (whiteEvent V P Q n)) atTop (𝓝 0):=by
  apply squeeze_zero' (Eventually.of_forall (fun n=>measureReal_nonneg)) _ (one (fun n=>magnify n (P.xlo,P.ylo)))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  exact measureReal_mono (μ:=μ) (point_requires_original_arm V P Q flat short off np)

theorem white_reverse (V P Q:Rect)(n:ℕ):whiteEvent V Q P n=whiteEvent V P Q n:=by
  ext ω
  exact ⟨fun ⟨a,ma,b,mb,w⟩=>⟨b,mb,a,ma,w.symm⟩,fun ⟨a,ma,b,mb,w⟩=>⟨b,mb,a,ma,w.symm⟩⟩

#print axioms point_requires_original_arm
#print axioms white_point_tiny
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
