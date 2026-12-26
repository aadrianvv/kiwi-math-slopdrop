import KiwiLean.R404.Dec26NestedEveryMeshPorts
import KiwiLean.R404.Dec26GenuineCoreMargins
import KiwiLean.R404.Dec26TrueLiveShoulderPrice
/-! Width, separation and non-vanishing ports of the all-mesh integer
bracket. Moving banks may have collapsed onto a single site; its
location still has macroscopic distance from the opposite bank. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem near_edges_gap {P Q P' Q':Rect}{e n:ℕ}(pv:validRect P)(qv:validRect Q)
    (apart:Disjoint P.sites Q.sites)(pn:nearEdges P' (Frame.scaleRect P n) e)
    (qn:nearEdges Q' (Frame.scaleRect Q n) e){x y:Site}(a:x∈P'.sites)(b:y∈Q'.sites):
    n≤latticeDist x y+2*e:=by
  have ig (s t:ℤ)(sl:s<t):s*n+(n:ℤ)≤t*n:=by
    calc s*n+(n:ℤ)=(s+1)*n:=by ring
         _≤t*n:=mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)
  have f:=Rect.inside_sub pn.1 a
  have g:=Rect.inside_sub qn.1 b
  change P.xlo*n-e≤x.1 ∧ x.1≤P.xhi*n+e ∧ P.ylo*n-e≤x.2 ∧ x.2≤P.yhi*n+e at f
  change Q.xlo*n-e≤y.1 ∧ y.1≤Q.xhi*n+e ∧ Q.ylo*n-e≤y.2 ∧ y.2≤Q.yhi*n+e at g
  change n≤max (y.1-x.1).natAbs (y.2-x.2).natAbs+2*e
  rcases flat_disjoint_axis P Q pv qv apart with h|h|h|h <;> have:=ig _ _ h <;> omega

theorem shifted_integer_span (A:Rect)(u:Site)(r:ℕ):
    integerSpan (movedBoard A u) r↔integerSpan A r:=by
  dsimp only [integerSpan,movedBoard]
  omega

theorem growing_bracket_span {D A V:Rect}{m a e B:ℕ}(bounds:coordBound D B)(inside:A.inside D)
    (close:nearEdges V (Frame.scaleRect A (m+a)) e)(large:a≤m)(ep:e≤m):
    integerSpan V (m*(4*B+2)):=by
  obtain ⟨lx,hx,ly,hy⟩:=inside
  obtain ⟨xl,xh,yl,yh⟩:=close.1
  obtain ⟨bx,ex,byy,ey⟩:=bounds
  change A.xlo*(m+a:ℕ)-(e:ℤ)≤V.xlo at xl
  change V.xhi≤A.xhi*(m+a:ℕ)+(e:ℤ) at xh
  change A.ylo*(m+a:ℕ)-(e:ℤ)≤V.ylo at yl
  change V.yhi≤A.yhi*(m+a:ℕ)+(e:ℤ) at yh
  have bu (x y:ℤ)(h:y-x≤2*(B:ℤ)):
      (y-x)*(m+a:ℕ)≤(m:ℤ)*(4*B):=by
    have le:(m+a:ℕ)≤2*m:=by omega
    have mp:0≤((m+a:ℕ):ℤ):=Int.natCast_nonneg _
    have bp:0≤2*(B:ℤ):=by positivity
    calc (y-x)*(m+a:ℕ)≤(2*(B:ℤ))*(m+a:ℕ):=mul_le_mul_of_nonneg_right h mp
         _≤(2*(B:ℤ))*(2*m):=mul_le_mul_of_nonneg_left (by exact_mod_cast le) bp
         _=_:=by ring
  have X:=bu A.xlo A.xhi (by omega)
  have Y:=bu A.ylo A.yhi (by omega)
  have pn:(e:ℤ)≤m:=by exact_mod_cast ep
  dsimp only [integerSpan]
  push_cast at X Y xl xh yl yh ⊢
  constructor <;> nlinarith only [X,Y,pn,xl,xh,yl,yh]

theorem near_edges_refl (D:Rect)(e:ℕ):nearEdges D D e:=by
  dsimp only [nearEdges,Rect.inside,Rect.grow]
  have nonneg:=Int.natCast_nonneg e
  omega

#print axioms near_edges_gap
#print axioms growing_bracket_span
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
