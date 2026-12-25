import KiwiLean.R404.Dec25CorridorSnappedLeaf
import KiwiLean.R404.Dec25CorridorElbowOracle

/-! No boundary general-position assumption for the original ports:
taking the two actual staircase children of an axial elbow preserves its
system of snapped cuts. If two macroscopic edges coincide, the original
integer offsets decide which wall was retained. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set
open scoped Topology Classical

def SnapCut.lowerOf (a b:SnapCut):SnapCut:=if a.ordered b then a else b
def SnapCut.upperOf (a b:SnapCut):SnapCut:=if a.ordered b then b else a
def SnapCut.bump (a:SnapCut):SnapCut:=(a.1,a.2+1)

theorem SnapCut.chosen (a b:SnapCut)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (z:ℕ→ℝ→ℤ)(cs:∀u,Tendsto (fun n=>(z n u:ℝ)/R n) atTop (𝓝 u)):
    ∀ᶠ n in atTop,(a.lowerOf b).value z n=min (a.value z n) (b.value z n) ∧
      (a.upperOf b).value z n=max (a.value z n) (b.value z n):=by
  filter_upwards [a.compare b R rp inf z (cs _) (cs _)] with n ord
  by_cases h:a.ordered b
  · simp only [lowerOf,upperOf,ite_eq_left h,min_eq_left (ord.mpr h),max_eq_right (ord.mpr h),and_self]
  have rev: b.value z n≤a.value z n:=le_of_not_ge (fun e=>h (ord.mp e))
  simp only [lowerOf,upperOf,ite_eq_right h,min_eq_right rev,max_eq_left rev,and_self]

def SnapPort.elbow (U:SnapPort)(k l:SnapCut)(q:Quadrant)(side:Bool):SnapPort:=
  if side then if q.2 then {U with yl:=U.yl.upperOf l.bump} else {U with yh:=U.yh.lowerOf l}
  else if q.1 then {U with xl:=U.xl.upperOf k.bump} else {U with xh:=U.xh.lowerOf k}

theorem SnapPort.elbow_exact (U:SnapPort)(k l:SnapCut)(q:Quadrant)(side:Bool)
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a)):
    ∀ᶠ n in atTop,(U.elbow k l q side).digitize x y n =
      elbowRect (U.digitize x y n) (k.value x n,l.value y n) q side:=by
  filter_upwards [U.xl.chosen k.bump R rp inf x cx,U.xh.chosen k R rp inf x cx,
    U.yl.chosen l.bump R rp inf y cy,U.yh.chosen l R rp inf y cy] with n a b c d
  have eb (j:SnapCut)(z:ℕ→ℝ→ℤ):j.bump.value z n=j.value z n+1:=by simp [SnapCut.bump,SnapCut.value,add_assoc]
  rcases q with ⟨px,py⟩
  cases side <;> cases px <;> cases py <;>
    simp only [elbow,digitize,elbowRect,Bool.false_eq_true,ite_true,ite_false,a.2,b.1,c.2,d.1,eb]

theorem SnapPort.clip_elbow (P U:SnapPort)(k l:SnapCut)(q:Quadrant)(side:Bool)
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a)):
    (∀ᶠ n in atTop,((P.digitize x y n).clip (elbowRect (U.digitize x y n) (k.value x n,l.value y n) q side)).sites.Nonempty) ∨
     ∀ᶠ n in atTop,((P.digitize x y n).clip (elbowRect (U.digitize x y n) (k.value x n,l.value y n) q side)).sites=∅:=by
  have eq:=U.elbow_exact k l q side R rp inf x y cx cy
  rcases P.clip_stable (U.elbow k l q side) R rp inf x y cx cy with yes|no
  · left;filter_upwards [eq,yes] with n e h; rwa [←e]
  right;filter_upwards [eq,no] with n e h; rwa [←e]

#print axioms SnapPort.elbow_exact
#print axioms SnapPort.clip_elbow
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

