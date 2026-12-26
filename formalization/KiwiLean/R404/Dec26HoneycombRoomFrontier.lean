import KiwiLean.R404.Dec25CorridorPhysicalAxes
import KiwiLean.R404.Dec25CorridorCartesianClearance
import KiwiLean.R404.Dec26HoneycombEnclosingWitnesses

/-! Midpoint orientation and both end margins for the physical wall,
in the Cartesian supremum metric used in CCK (3). No flatness is
assumed for the competing digital enclosure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.HexRadius
open Real Set Metric Cutoff.Moment.Seam

def physical (w:Plane):ℝ×ℝ:=(w 0,w 1)
def roomInterior (l h b t:ℤ):Set Plane:=
  nativeAxes ⁻¹' (Ioo (l:ℝ) (h:ℝ) ×ˢ Ioo (b:ℝ) (t:ℝ))

theorem room_face_coordinates {l h b t:ℤ}(wh:l<h)(ht:b<t){w:Plane}
    (hw:w∈frontier (roomInterior l h b t)):
    ((l:ℝ)≤(nativeAxes w).1 ∧ (nativeAxes w).1≤h) ∧
    ((b:ℝ)≤(nativeAxes w).2 ∧ (nativeAxes w).2≤t) ∧
    ((nativeAxes w).1=l ∨ (nativeAxes w).1=h ∨ (nativeAxes w).2=b ∨ (nativeAxes w).2=t):=by
  have wh':(l:ℝ)<h:=by exact_mod_cast wh
  have ht':(b:ℝ)<t:=by exact_mod_cast ht
  change w∈frontier (nativeAxes ⁻¹' (Ioo (l:ℝ) h ×ˢ Ioo (b:ℝ) t)) at hw
  rw [←nativeAxes.preimage_frontier] at hw
  change nativeAxes w∈frontier (Ioo (l:ℝ) h ×ˢ Ioo (b:ℝ) t) at hw
  rw [frontier,closure_prod_eq,closure_Ioo wh'.ne,closure_Ioo ht'.ne,
    (isOpen_Ioo.prod isOpen_Ioo).interior_eq] at hw
  obtain ⟨⟨a,c⟩,no⟩:=hw
  refine ⟨a,c,?_⟩
  by_contra! neg
  exact no ⟨⟨lt_of_le_of_ne a.1 neg.1.symm,lt_of_le_of_ne a.2 neg.2.1⟩,
    lt_of_le_of_ne c.1 neg.2.2.1.symm,lt_of_le_of_ne c.2 neg.2.2.2⟩

private theorem ybound (x y:Plane):abs (x 1-y 1)≤dist (physical x) (physical y):=by
  change _≤max _ |x 1-y 1|
  exact le_max_right ..

private theorem height_ge {w:Plane}{b:ℤ}(z:(b:ℝ)≤(nativeAxes w).2):
    Real.sqrt 3*(b:ℝ)/2≤w 1:=by
  change (b:ℝ)≤2*w 1/Real.sqrt 3 at z
  have := (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp z
  linarith only [this,mul_comm (b:ℝ) (Real.sqrt 3)]

private theorem height_eq {w:Plane}{b:ℤ}(z:(nativeAxes w).2=(b:ℝ)):
    w 1=Real.sqrt 3*(b:ℝ)/2:=by
  change 2*w 1/Real.sqrt 3=(b:ℝ) at z
  have v:=(div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num))).mp z
  linarith only [v,mul_comm (b:ℝ) (Real.sqrt 3)]

theorem lowest_tip_far {l h b t:ℤ}(wh:l<h)(ht:b<t)(i:Site)(floor:i.2≤b)
    {w:Plane}(boundary:w∈frontier (roomInterior l h b t)):
    1/Real.sqrt 3 ≤ dist (physical (tip i (-1))) (physical w):=by
  obtain ⟨_,⟨bw,_⟩,_⟩:=room_face_coordinates wh ht boundary
  have sy:=(height_ge bw)
  have f:(i.2:ℝ)≤b:=by exact_mod_cast floor
  have bf:=mul_le_mul_of_nonneg_left f (Real.sqrt_nonneg 3)
  have H:=ybound (tip i (-1)) w
  have Y:(tip i (-1)) 1=Real.sqrt 3*(i.2:ℝ)/2-1/Real.sqrt 3:=by
    change Real.sqrt 3*(i.2:ℝ)/2+(-1)/Real.sqrt 3=_
    ring
  rw [Y] at H
  linarith only [sy,bf,H,neg_le_abs (Real.sqrt 3*(i.2:ℝ)/2-1/Real.sqrt 3-w 1)]

theorem middle_tip_far {l h b t:ℤ}(wide:l+4≤h)(height:b+2≤t)
    {w:Plane}(boundary:w∈frontier (roomInterior l h b t)):
    1/Real.sqrt 3 ≤ dist (physical (tip (l+2,b) 1)) (physical w):=by
  let z:=tip (l+2,b) 1
  let s:=Real.sqrt 3
  have sp:0<s:=Real.sqrt_pos.mpr (by norm_num)
  have ss:s^2=3:=Real.sq_sqrt (by norm_num)
  have inv:1/s=s/3:=(div_eq_iff sp.ne').mpr (by nlinarith only [ss])
  have smax:s≤2:=by nlinarith only [ss,sp]
  have xv:(nativeAxes z).1=(l:ℝ)+2-1/3:=by
    change (((l+2:ℤ):ℝ)+(b:ℝ)/2)-(s*(b:ℝ)/2+1/s)/s=_
    rw [Int.cast_add,Int.cast_ofNat,inv]
    field_simp [sp.ne']
    ring
  have yv:z 1=s*(b:ℝ)/2+s/3:=by
    change s*(b:ℝ)/2+1/s=_;rw [inv]
  have lr:(l:ℝ)+4≤h:=by exact_mod_cast wide
  have bt:(b:ℝ)+2≤t:=by exact_mod_cast height
  obtain ⟨_,_,endp⟩:=room_face_coordinates (by omega) (by omega) boundary
  have ax:abs ((nativeAxes z).1-(nativeAxes w).1) ≤2*dist (physical z) (physical w):=
    (axes_lipschitz (physical z) (physical w)).1
  have ay:=ybound z w
  rw [xv] at ax
  rw [yv] at ay
  change 1/s≤dist (physical z) (physical w)
  rw [inv]
  rcases endp with e|e|e|e
  · rw [e] at ax
    linarith only [ax,le_abs_self ((l:ℝ)+2-1/3-l),smax]
  · rw [e] at ax
    linarith only [ax,neg_le_abs ((l:ℝ)+2-1/3-h),lr,smax]
  · rw [height_eq e] at ay
    change abs (s*(b:ℝ)/2+s/3-s*(b:ℝ)/2)≤_ at ay
    linarith only [ay,le_abs_self (s*(b:ℝ)/2+s/3-s*(b:ℝ)/2)]
  · rw [height_eq e] at ay
    have d:=mul_le_mul_of_nonneg_left bt sp.le
    change abs (s*(b:ℝ)/2+s/3-s*(t:ℝ)/2)≤_ at ay
    linarith only [ay,neg_le_abs (s*(b:ℝ)/2+s/3-s*(t:ℝ)/2),d,sp]

#print axioms lowest_tip_far
#print axioms middle_tip_far
end KiwiLean.R404.Triangular.GPSPlane.HexRadius
end
