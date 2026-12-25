import KiwiLean.R404.Dec25CorridorStableRowLabels
import KiwiLean.R404.Dec25CorridorSplitPortGeometry
import KiwiLean.R404.Dec25CorridorCrossCover

/-! An eventual-membership rule for two orthogonal active gate
rows. Equality of an original wall and the undisturbed reflex line is
allowed. After fixing the latch and transverse phase, membership in
each clipped child and all deleted corner bins stabilizes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem rectangle_center_bit (R:ℕ→ℝ)(rp:∀n,0 < R n)(B:ℕ→Rect)(c:ℕ→Site)
    {l h a:ℝ×ℝ}(dl:PortLimit R B l h)
    (cx:Tendsto (fun n=>((c n).1:ℝ)/R n) atTop (𝓝 a.1))
    (cy:Tendsto (fun n=>((c n).2:ℝ)/R n) atTop (𝓝 a.2))
    (reg:l.1≠a.1 ∧ a.1≠h.1 ∧ l.2≠a.2 ∧ a.2≠h.2):
    ∀ᶠ n in atTop,c n∈(B n).sites ↔ l.1<a.1 ∧ a.1<h.1 ∧ l.2<a.2 ∧ a.2<h.2:=by
  filter_upwards [scaled_integer_order R rp _ _ dl.xl cx reg.1,scaled_integer_order R rp _ _ cx dl.xh reg.2.1,
    scaled_integer_order R rp _ _ dl.yl cy reg.2.2.1,scaled_integer_order R rp _ _ cy dl.yh reg.2.2.2] with n a b c d
  exact and_congr a.1 (and_congr b.1 (and_congr c.1 d.1))

theorem cross_center_scaled {n:ℕ}(R:ℕ→ℝ)(lev base:ℕ→Bool→ℤ)(r:ℕ→ℕ)
    (v a:Bool→ℝ)(s:ℝ)(lv:∀b,Tendsto (fun j=>(lev j b:ℝ)/R j) atTop (𝓝 (v b)))
    (ba:∀b,Tendsto (fun j=>(base j b:ℝ)/R j) atTop (𝓝 (a b)))
    (rr:Tendsto (fun j=>(r j:ℝ)/R j) atTop (𝓝 s))(i:Bool×Fin n)(b:Bool):
    Tendsto (fun j=>(axisCoord b (crossCenter (lev j) (base j) (r j) i):ℝ)/R j) atTop
      (𝓝 (if b=i.1 then v b else a i.1+(i.2.val:ℝ)*s)):=by
  obtain ⟨e,k⟩:=i
  have tang := (ba e).add (rr.const_mul (k.val:ℝ))
  cases b <;> cases e <;> simp only [axisCoord,crossCenter,rowPoint,Int.cast_add,Int.cast_mul,
    Int.cast_natCast,add_div,mul_div_assoc,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
    at * <;> first | exact lv _ | exact tang

theorem elbow_row_labels {n:ℕ}{J:Bool→Type*}[∀b,Fintype (J b)](R:ℕ→ℝ)(rp:∀i,0 < R i)
    (D:ℕ→Set Site)(lev base:ℕ→Bool→ℤ)(r w:ℕ→ℕ)(a:Bool→ℝ)(s t:ℝ)
    (levels:ℕ→∀b:Bool,J b→ℤ)(x:∀b:Bool,J b→ℝ)
    (lim:∀b i,Tendsto (fun j=>(levels j b i:ℝ)/R j) atTop (𝓝 (x b i)))
    (ba:∀b,Tendsto (fun j=>(base j b:ℝ)/R j) atTop (𝓝 (a b)))
    (rr:Tendsto (fun j=>(r j:ℝ)/R j) atTop (𝓝 s))(ww:Tendsto (fun j=>(w j:ℝ)/R j) atTop (𝓝 t))
    (inside:∀i:Bool×Fin n,∃p:Prop,∀ᶠ j in atTop,crossCenter (lev j) (base j) (r j) i∈D j ↔ p)
    (clear:∀i:Bool×Fin n,∀k:J (!i.1),let y:=a i.1+(i.2.val:ℝ)*s; x (!i.1) k≠y-t ∧ y+t≠x (!i.1) k):
    ∃A:Bool×Fin n→Prop,∀ᶠ j in atTop,∀i:Bool×Fin n,
        crossActive (lev j) (base j) (r j) (w j) (fun b=>Finset.univ.image (levels j b)) (D j) i ↔ A i:=by
  choose p cp using inside
  let k(i:Bool×Fin n):=a i.1+(i.2.val:ℝ)*s
  refine ⟨fun i=>p i ∧ ∀j,x (!i.1) j<k i-t ∨ k i+t<x (!i.1) j,Filter.eventually_all.mpr ?_⟩
  intro i
  have tt:Tendsto (fun j=>(axisCoord (!i.1) (crossCenter (lev j) (base j) (r j) i):ℝ)/R j) atTop
      (𝓝 (k i)):=by
    rcases i with ⟨b,i⟩
    cases b <;> simpa only [k,Bool.not_false,Bool.not_true,axisCoord,rowPoint,crossCenter,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,add_div,mul_div_assoc,ite_true,ite_false,Bool.false_eq_true]
      using (ba _).add (rr.const_mul (i.val:ℝ))
  have gd:=cofinal_off_level_bits R rp (fun j=>levels j (!i.1)) (x (!i.1))
    (fun j=>axisCoord (!i.1) (crossCenter (lev j) (base j) (r j) i)) w (lim _) tt ww (clear i)
  filter_upwards [cp i,gd] with j hj hg
  exact and_congr hj hg

#print axioms rectangle_center_bit
#print axioms cross_center_scaled
#print axioms elbow_row_labels
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
