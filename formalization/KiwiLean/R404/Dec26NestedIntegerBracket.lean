import KiwiLean.R404.Dec26PhysicalWindowExtent
/-! An integer inner board common to every bounded perturbation of a
dilated rectangle, not merely a favourable subsequence. It is an exact
translated multiple of the SAME shape. Works for boards in any quadrant
and terminals on arbitrary sides of the board. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def movedBoard (D:Rect)(u:Site):Rect:=
 ⟨D.xlo+u.1,D.xhi+u.1,D.ylo+u.2,D.yhi+u.2⟩
def nearEdges (P Q:Rect)(e:ℕ):Prop:=P.inside (Q.grow e) ∧ Q.inside (P.grow e)
def lowerShift (D:Rect)(a e:ℕ):Site:=(D.xlo*a+e,D.ylo*a+e)

private theorem inner_line {l h fl fh:ℤ}{m a e B:ℕ}(positive:l<h)
    (low:-(B:ℤ)≤l)(hi:h≤B)(en:2*e≤a)
    (ll:l*(m+a:ℕ)-(e:ℤ)≤fl)(lu:fl≤l*(m+a:ℕ)+(e:ℤ))
    (hl:h*(m+a:ℕ)-(e:ℤ)≤fh)(hu:fh≤h*(m+a:ℕ)+(e:ℤ)):
    let o:=l*(a:ℤ)+e
    let W:=((2*e+a*(2*B):ℕ):ℤ)
    fl≤l*(m:ℤ)+o ∧ h*(m:ℤ)+o≤fh ∧ l*(m:ℤ)+o-W≤fl ∧ fh≤h*(m:ℤ)+o+W:=by
  dsimp only
  have a0:=Int.natCast_nonneg a
  have e0:=Int.natCast_nonneg e
  have g:(2:ℤ)*e≤a:=by exact_mod_cast en
  have g0:(a:ℤ)≤a*(h-l):=by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤h-l by omega) a0
  have g1:(a:ℤ)*(h-l)≤a*(2*B):=mul_le_mul_of_nonneg_left (by omega) a0
  have b0:=Int.natCast_nonneg B
  have w0:=mul_nonneg a0 (show (0:ℤ)≤2*B by omega)
  push_cast at ll lu hl hu ⊢
  constructor
  · linarith only [lu]
  constructor
  · nlinarith only [hl,g,g0]
  constructor
  · nlinarith only [ll,w0]
  nlinarith only [hu,g1,e0]

theorem common_inner_board (D D':Rect)(B:ℕ){m a e:ℕ}(pos:D.xlo<D.xhi ∧ D.ylo<D.yhi)
    (span:coordBound D B)(en:2*e≤a)(near:nearEdges D' (Frame.scaleRect D (m+a)) e):
    let inner:=movedBoard (Frame.scaleRect D m) (lowerShift D a e)
    inner.inside D' ∧ D'.inside (inner.grow (2*e+a*(2*B))):=by
  obtain ⟨⟨xl,xh,yl,yh⟩,⟨xp,xq,yp,yq⟩⟩:=near
  have x:=inner_line (m:=m) (a:=a) (e:=e) (B:=B) pos.1 span.1 span.2.1 en xl
      (show D'.xlo≤D.xlo*(m+a:ℕ)+(e:ℤ) by change D'.xlo-(e:ℤ)≤D.xlo*(m+a:ℕ) at xp;omega)
      (show D.xhi*(m+a:ℕ)-(e:ℤ)≤D'.xhi by change D.xhi*(m+a:ℕ)≤D'.xhi+(e:ℤ) at xq;omega) xh
  have y:=inner_line (m:=m) (a:=a) (e:=e) (B:=B) pos.2 span.2.2.1 span.2.2.2 en yl
      (show D'.ylo≤D.ylo*(m+a:ℕ)+(e:ℤ) by change D'.ylo-(e:ℤ)≤D.ylo*(m+a:ℕ) at yp;omega)
      (show D.yhi*(m+a:ℕ)-(e:ℤ)≤D'.yhi by change D.yhi*(m+a:ℕ)≤D'.yhi+(e:ℤ) at yq;omega) yh
  exact ⟨⟨x.1,x.2.1,y.1,y.2.1⟩,x.2.2.1,x.2.2.2,y.2.2.1,y.2.2.2⟩

theorem located_multiple (K e n:ℕ)(kp:0<K)(en:2*e≤n):
    ∃m a:ℕ,n=K*m+a ∧ 2*e≤a ∧ a<2*e+K:=by
  let q:=n-2*e
  refine ⟨q/K,2*e+q%K,?_,by omega,?_⟩
  · have eq:=Nat.mod_add_div q K
    have eq':q+2*e=n:=by dsimp only [q];omega
    omega
  have sm:=Nat.mod_lt q kp
  omega

#print axioms common_inner_board
#print axioms located_multiple
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
