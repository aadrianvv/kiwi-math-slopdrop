import KiwiLean.R404.Dec23SquareColorSeparator
import KiwiLean.R404.Dec23PlanarSquareSigns
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.ProjIcc
/-! Genuine continuum Hex theorem: for any two closed sets covering the
square, even if they overlap, one color has a compact connected left/right
crossing or the other has a compact connected bottom/top crossing.
An arbitrary Jordan chart is handled subsequently by continuous image. -/
noncomputable section
namespace KiwiLean.R404.SquareDuality
open Set TopologicalSpace Metric Real
open scoped unitInterval

abbrev squareI:=Icc (0:ℝ) 1
abbrev board:=squareI×squareI

def edge (axis:Bool)(z:squareI):Set board:={u| (if axis then u.2 else u.1)=z}
theorem edge_closed (axis:Bool)(z:squareI):IsClosed (edge axis z):=by
  cases axis
  · exact isClosed_eq continuous_fst continuous_const
  · exact isClosed_eq continuous_snd continuous_const
theorem edge_opposite (axis:Bool):Disjoint (edge axis (0:squareI)) (edge axis 1):=by
  apply disjoint_left.mpr
  intro x a b
  have ea:(if axis then x.2 else x.1)=(0:squareI):=a
  have eb:(if axis then x.2 else x.1)=(1:squareI):=b
  exact zero_ne_one (ea.symm.trans eb)

def clipped (p:ℝ×ℝ):board:=
   (projIcc (0:ℝ) 1 zero_le_one p.1,projIcc (0:ℝ) 1 zero_le_one p.2)
theorem continuous_clipped:Continuous clipped:=
  (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)

theorem closed_square_hex {A B:Set board}(ca:IsClosed A)(cb:IsClosed B)(cover:∀x:board,x∈A ∨ x∈B):
  touches A (edge false 0) (edge false 1) ∨ touches B (edge true 0) (edge true 1):=by
  by_contra! no
  obtain ⟨f,fl,fr,fc⟩:=closed_color_separator ca (edge_closed false 0) (edge_closed false 1) (edge_opposite false) no.1
  obtain ⟨g,gl,gr,gc⟩:=closed_color_separator cb (edge_closed true 0) (edge_closed true 1) (edge_opposite true) no.2
  let F:=fun p:ℝ×ℝ=>Complex.mk (1/2-f (clipped p)) (g (clipped p)-1/2)
  have cont:Continuous F:=Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub (f.continuous.comp continuous_clipped)).prodMk ((g.continuous.comp continuous_clipped).sub continuous_const))
  have xm (t:ℝ):clipped (0,t)∈edge false 0:=by change projIcc (0:ℝ) 1 zero_le_one 0=0;simp
  have xp (t:ℝ):clipped (1,t)∈edge false 1:=by change projIcc (0:ℝ) 1 zero_le_one 1=1;simp
  have ym (t:ℝ):clipped (t,0)∈edge true 0:=by change projIcc (0:ℝ) 1 zero_le_one 0=0;simp
  have yp (t:ℝ):clipped (t,1)∈edge true 1:=by change projIcc (0:ℝ) 1 zero_le_one 1=1;simp
  obtain ⟨p,hp⟩:=Banks.square cont (fun t=>by dsimp only [F];rw [fl _ (xm t)];norm_num)
    (fun t=>by dsimp only [F];rw [fr _ (xp t)];norm_num)
    (fun t=>by dsimp only [F];rw [gl _ (ym t)];norm_num)
    (fun t=>by dsimp only [F];rw [gr _ (yp t)];norm_num)
  rcases cover (clipped p) with a|b
  · have re:1/2-f (clipped p)=0:=congrArg Complex.re hp
    rcases fc _ a with h|h <;> linarith only [re,h]
  · have im:g (clipped p)-1/2=0:=congrArg Complex.im hp
    rcases gc _ b with h|h <;> linarith only [im,h]
#print axioms closed_square_hex
end KiwiLean.R404.SquareDuality