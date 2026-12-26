import KiwiLean.R007.ExactTrueFullGrid
import KiwiLean.R007.ExactOriginalOrientedProbes
/-! Express the actual finite all-gates event by the physical probes
in the two-area lattice limit, including the unweighted count gate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
def meshWall {i:Type*}(t:i→ℝ):Option i→LateWall
  | none=>.count
  | some j=>.cut (t j)
def markOffset {i:Type*}(t:i→ℝ)(tol endMark δ:ℝ):Option i→ℝ
  | none=>tol+δ
  | some j=>endMark+t j*δ
def rawwing {w v:ℕ}(M:ℝ)(q:Tilt)(L:ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ)(h:LateProbe):ℝ:=
  h.read M L (genuineWing q L A)-h.read M L (genuineWing q L B)
def actualMarkOffset {i:Type*}{L:ℕ}(t:i→ℝ)(M:ℝ)(q:Tilt)(w v:ℕ)(lp:0<L)(x y:Fin L→ℕ):Option i→ℝ:=
  markOffset t (cutTolerance lp (contrastRow (x,y))/sqrt M) ((earlyEnd x y:ℝ)/(M*sqrt M)) (sideOffset q L w v/sqrt M)

theorem one_grid_raw {i:Type*}{L w v:ℕ}(M:ℝ)(q:Tilt)(lp:0<L)(x y:Fin L→ℕ)
    (A:Fin w→ℕ)(B:Fin v→ℕ)(t:i→ℝ)(r:ℝ):
    oneTrueGrid M q lp x y A B t r ↔
      ∀h:Option i,r≤rawwing M q L A B (meshWall t h).probe + actualMarkOffset t M q w v lp x y h:=by
  let δ:=sideOffset q L w v/sqrt M
  let tol:=(cutTolerance lp (contrastRow (x,y)))/sqrt M
  let e:=(earlyEnd x y:ℝ)/(M*sqrt M)
  have Z:rawwing M q L A B (meshWall t none).probe+actualMarkOffset t M q w v lp x y none=tol+centeredSlope q L A B/sqrt M+δ:=by
    change ((∑k,genuineWing q L A k)/sqrt M-(∑k,genuineWing q L B k)/sqrt M)+(tol+δ)=_
    unfold centeredSlope;ring
  have S(j:i):rawwing M q L A B (meshWall t (some j)).probe+actualMarkOffset t M q w v lp x y (some j)=realScaledRead M q L A B e δ (t j):=by
    change (realCut L (M*t j) _/(M*sqrt M)-realCut L (M*t j) _/(M*sqrt M))+(e+t j*δ)=_
    unfold realScaledRead;ring
  constructor
  · intro H j;cases j with
    | none=>rw[Z];exact H.1
    | some j=>rw[S];exact H.2 j
  · intro H;exact ⟨(H none).trans_eq Z,fun j=>(H (some j)).trans_eq (S j)⟩

def trueGridOffset {i:Type*}{L:ℕ}(t:i→ℝ)(M:ℝ)(q:Tilt)(w v:ℕ)(lp:0<L)(x y:ArrayPair L)(j:Bool×Option i):ℝ:=
  if j.1 then actualMarkOffset t M q v w lp y.2 x.2 j.2 else actualMarkOffset t M q w v lp x.1 y.1 j.2

theorem actual_mesh_iff_FDD {i:Type*}{L w v:ℕ}(M:ℝ)(q:Tilt)(lp:0<L)(x y:ArrayPair L)
    (A:ArrayPair w)(B:ArrayPair v)(t:i→ℝ)(r:ℝ):
    twoTrueGrid M q lp x y A B t r ↔
      ∀j:Bool×Option i,0≤selectedRead M q L L A B j.1 (meshWall t j.2).probe+
        (trueGridOffset t M q w v lp x y j-r):=by
  unfold twoTrueGrid;rw[one_grid_raw,one_grid_raw]
  constructor
  · rintro ⟨X,Y⟩ ⟨s,j⟩;cases s
    · change 0≤rawwing M q L A.1 B.1 _+(actualMarkOffset _ _ _ _ _ _ _ _ _-r);linarith only[X j]
    · change 0≤rawwing M q L B.2 A.2 _+(actualMarkOffset _ _ _ _ _ _ _ _ _-r);linarith only[Y j]
  · intro H;constructor
    · intro j;have T:=H (false,j);change 0≤rawwing M q L A.1 B.1 _+(actualMarkOffset _ _ _ _ _ _ _ _ _-r) at T;linarith only[T]
    · intro j;have T:=H (true,j);change 0≤rawwing M q L B.2 A.2 _+(actualMarkOffset _ _ _ _ _ _ _ _ _-r) at T;linarith only[T]
#print axioms actual_mesh_iff_FDD
end KiwiLean.R007.BlockFourier.MacroBridge

