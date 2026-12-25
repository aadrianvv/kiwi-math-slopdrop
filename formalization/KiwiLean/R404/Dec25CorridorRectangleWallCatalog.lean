import KiwiLean.R404.Dec25CorridorRailGeometry
import KiwiLean.R404.Dec25CorridorPerpendicularRows
import KiwiLean.R404.Dec25CorridorTerminalGauge

/-! The integer coordinate catalog of a finite family of literal closed
rectangles uses lower edge minus one and upper edge. Its size, convergence,
and predicate-coding properties require no regularity or positive widths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

def rectWall (A:Rect)(b u:Bool):ℤ:=
  if b then if u then A.yhi else A.ylo-1 else if u then A.xhi else A.xlo-1

def rectWallLimit (l h:ℝ×ℝ)(b u:Bool):ℝ:=
  if b then if u then h.2 else l.2 else if u then h.1 else l.1

theorem wall_scaled (R:ℕ→ℝ)(inf:Tendsto R atTop atTop)(D:ℕ→Rect){l h:ℝ×ℝ}
    (c:PortLimit R D l h)(b u:Bool):
    Tendsto (fun n=>(rectWall (D n) b u:ℝ)/R n) atTop (𝓝 (rectWallLimit l h b u)):=by
  have one:=scaled_constant R inf 1
  cases b <;> cases u
  · change Tendsto (fun n=>(((D n).xlo-1:ℤ):ℝ)/R n) atTop (𝓝 l.1)
    simp only [Int.cast_sub,Int.cast_one,sub_div]
    simpa only [sub_zero] using c.xl.sub one
  · exact c.xh
  · change Tendsto (fun n=>(((D n).ylo-1:ℤ):ℝ)/R n) atTop (𝓝 l.2)
    simp only [Int.cast_sub,Int.cast_one,sub_div]
    simpa only [sub_zero] using c.yl.sub one
  · exact c.yh

def rectCatalog {I:Type*}[Fintype I](D:I→Rect)(b:Bool):Finset ℤ:=
  Finset.univ.image (fun i:I×Bool=>rectWall (D i.1) b i.2)

theorem catalog_fixed {I:Type*}[Fintype I](D:I→Rect)(i:I):
    FixedBy (rectCatalog D false) (rectCatalog D true) (D i).sites:=by
  have inside (b u:Bool):rectWall (D i) b u∈rectCatalog D b:=
    Finset.mem_image.mpr ⟨(i,u),Finset.mem_univ _,rfl⟩
  exact rectangle_fixed _ (inside false false) (inside false true) (inside true false) (inside true true)

theorem bounded_moving_rectangle (R:ℕ→ℝ)(rp:∀n,0<R n)(D:ℕ→Rect){l h:ℝ×ℝ}(dl:PortLimit R D l h):
    ∃a b:ℝ,∀ᶠ n in atTop,∀e z,z∈(D n).sites→a≤(axisCoord e z:ℝ)/R n ∧ (axisCoord e z:ℝ)/R n≤b:=by
  let a:=min l.1 l.2-1
  let b:=max h.1 h.2+1
  refine ⟨a,b,?_⟩
  have a0:a<l.1:=(sub_lt_self _ (by norm_num:0<(1:ℝ))).trans_le (min_le_left ..)
  have a1:a<l.2:=(sub_lt_self _ (by norm_num:0<(1:ℝ))).trans_le (min_le_right ..)
  have b0:h.1<b:=(le_max_left ..).trans_lt (lt_add_of_pos_right _ (by norm_num:0<(1:ℝ)))
  have b1:h.2<b:=(le_max_right ..).trans_lt (lt_add_of_pos_right _ (by norm_num:0<(1:ℝ)))
  filter_upwards [dl.xl.eventually_const_lt a0,dl.yl.eventually_const_lt a1,
    dl.xh.eventually_lt_const b0,dl.yh.eventually_lt_const b1] with n xl yl xh yh e z box
  obtain ⟨hx,jx,hy,jy⟩:=box
  cases e
  · exact ⟨xl.le.trans ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast hx)),
      (le_trans ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast jx)) xh.le)⟩
  exact ⟨yl.le.trans ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast hy)),
    (le_trans ((div_le_div_iff_of_pos_right (rp n)).mpr (by exact_mod_cast jy)) yh.le)⟩

#print axioms wall_scaled
#print axioms catalog_fixed
#print axioms bounded_moving_rectangle
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


