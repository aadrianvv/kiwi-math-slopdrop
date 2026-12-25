import KiwiLean.R404.Dec25CorridorClippedPorts

/-! A coordinate table may have genuine lower-dimensional layers:
for example, two edges at the same macroscopic coordinate but separated
by one site. Their existence is decided by their signed integer offsets,
not by strict comparison of the limiting real endpoints. This handles
physical paint faces and clipped wall terminals without an artificial
no-ties assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set
open scoped Topology

abbrev SnapCut:=ℝ×ℤ
def SnapCut.value (a:SnapCut)(z:ℕ→ℝ→ℤ)(n:ℕ):ℤ:=z n a.1+a.2
def SnapCut.ordered (a b:SnapCut):Prop:=a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2)

theorem SnapCut.limit (a:SnapCut)(R:ℕ→ℝ)(inf:Tendsto R atTop atTop)
    (z:ℕ→ℝ→ℤ)(hz:Tendsto (fun n=>(z n a.1:ℝ)/R n) atTop (𝓝 a.1)):
    Tendsto (fun n=>(a.value z n:ℝ)/R n) atTop (𝓝 a.1):=by
  simpa only [value,Int.cast_add,add_div,add_zero] using hz.add (scaled_constant R inf (a.2:ℝ))

theorem SnapCut.compare (a b:SnapCut)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (z:ℕ→ℝ→ℤ)(ca:Tendsto (fun n=>(z n a.1:ℝ)/R n) atTop (𝓝 a.1))
    (cb:Tendsto (fun n=>(z n b.1:ℝ)/R n) atTop (𝓝 b.1)):
    ∀ᶠ n in atTop,a.value z n≤b.value z n ↔a.ordered b:=by
  rcases lt_trichotomy a.1 b.1 with h|h|h
  · filter_upwards [(a.limit R inf z ca).eventually_lt (b.limit R inf z cb) h] with n nn
    have le:a.value z n≤b.value z n:=by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp nn).le
    exact ⟨fun _=>.inl h,fun _=>le⟩
  · apply Eventually.of_forall;intro n
    simp [value,ordered,h]
  filter_upwards [(b.limit R inf z cb).eventually_lt (a.limit R inf z ca) h] with n nn
  have lt:b.value z n<a.value z n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp nn
  exact iff_of_false lt.not_ge (fun o=>o.elim h.not_gt (fun e=>h.ne e.1.symm))

structure SnapPort where
  xl:SnapCut
  xh:SnapCut
  yl:SnapCut
  yh:SnapCut

def SnapPort.digitize (P:SnapPort)(x y:ℕ→ℝ→ℤ)(n:ℕ):Rect:=
  ⟨P.xl.value x n,P.xh.value x n,P.yl.value y n,P.yh.value y n⟩
def SnapPort.lower (P:SnapPort):ℝ×ℝ:=(P.xl.1,P.yl.1)
def SnapPort.upper (P:SnapPort):ℝ×ℝ:=(P.xh.1,P.yh.1)

theorem SnapPort.limits (P:SnapPort)(R:ℕ→ℝ)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a)):
    PortLimit R (P.digitize x y) P.lower P.upper :=
  ⟨P.xl.limit R inf x (cx _),P.xh.limit R inf x (cx _),
    P.yl.limit R inf y (cy _),P.yh.limit R inf y (cy _)⟩

def SnapPort.meets (P D:SnapPort):Prop:=
 (P.xl.ordered P.xh ∧ P.xl.ordered D.xh ∧ D.xl.ordered P.xh ∧ D.xl.ordered D.xh) ∧
 (P.yl.ordered P.yh ∧ P.yl.ordered D.yh ∧ D.yl.ordered P.yh ∧ D.yl.ordered D.yh)

set_option maxHeartbeats 600000 in
theorem SnapPort.meets_correct (P D:SnapPort)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a)):
    ∀ᶠ n in atTop,(((P.digitize x y n).clip (D.digitize x y n)).sites.Nonempty ↔P.meets D):=by
  have tx (a b:SnapCut):=a.compare b R rp inf x (cx _) (cx _)
  have ty (a b:SnapCut):=a.compare b R rp inf y (cy _) (cy _)
  filter_upwards [tx P.xl P.xh,tx P.xl D.xh,tx D.xl P.xh,tx D.xl D.xh,
                  ty P.yl P.yh,ty P.yl D.yh,ty D.yl P.yh,ty D.yl D.yh]
       with n x1 x2 x3 x4 y1 y2 y3 y4
  simp only [Rect.nonempty_iff,Rect.clip,digitize,meets,max_le_iff,le_min_iff,
    x1,x2,x3,x4,y1,y2,y3,y4,and_assoc]
  constructor <;> rintro ⟨a,b,c,d,e,f,g,h⟩ <;> exact ⟨a,c,b,d,e,g,f,h⟩

#print axioms SnapCut.compare
#print axioms SnapPort.meets_correct
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end



