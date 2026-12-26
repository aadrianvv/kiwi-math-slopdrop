import KiwiLean.R404.Dec26HalfGridLayout
import KiwiLean.R404.Dec26SegmentScale
/-! Genuine sharp, disjoint integer rectangles give macroscopic spacing
of their two dilated wired terminal cores *for free*. The winding tips
can also be dilated literally, even if a prescribed segment originally
lies on a wall or in a corner. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def validRect (P:Rect):Prop:=P.xlo≤P.xhi ∧ P.ylo≤P.yhi
theorem flat_disjoint_axis (P Q:Rect)(vp:validRect P)(vq:validRect Q)(off:Disjoint P.sites Q.sites):
    P.xhi<Q.xlo ∨ Q.xhi<P.xlo ∨ P.yhi<Q.ylo ∨ Q.yhi<P.ylo:=by
  by_contra! h
  let z:Site:=(max P.xlo Q.xlo,max P.ylo Q.ylo)
  have a:z∈P.sites:=⟨le_max_left ..,max_le vp.1 h.1,le_max_left ..,max_le vp.2 h.2.2.1⟩
  have b:z∈Q.sites:=⟨le_max_right ..,max_le h.2.1 vq.1,le_max_right ..,max_le h.2.2.2 vq.2⟩
  exact disjoint_left.mp off a b

theorem integral_terminal_gap {P Q:Rect}(vp:validRect P)(vq:validRect Q)(off:Disjoint P.sites Q.sites)
    {n:ℕ}{a b:Site}(aw:a∈(Frame.scaleRect P n).sites)(bw:b∈(Frame.scaleRect Q n).sites):
    n≤latticeDist a b:=by
  have law (s t:ℤ)(ll:s<t):s*n+(n:ℤ)≤t*n:=by
    calc s*n+(n:ℤ)=(s+1)*n:=by ring
         _≤t*n:=mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)
  change P.xlo*n≤a.1 ∧ a.1≤P.xhi*n ∧ P.ylo*n≤a.2 ∧ a.2≤P.yhi*n at aw
  change Q.xlo*n≤b.1 ∧ b.1≤Q.xhi*n ∧ Q.ylo*n≤b.2 ∧ b.2≤Q.yhi*n at bw
  change n≤max (b.1-a.1).natAbs (b.2-a.2).natAbs
  rcases flat_disjoint_axis P Q vp vq off with h|h|h|h <;> have:=law _ _ h <;> omega

theorem dilated_cores_apart {D P Q:Rect}(vp:validRect P)(vq:validRect Q)(off:Disjoint P.sites Q.sites)
    {n s:ℕ}(gap:2*s+1<n):
    Disjoint (core D (Frame.scaleRect P n) s) (core D (Frame.scaleRect Q n) s) ∧
    ∀a∈core D (Frame.scaleRect P n) s,∀b∈core D (Frame.scaleRect Q n) s,¬adjacent a b:=by
  have apart (u v:ℤ)(before:u<v):u*n+(n:ℤ)≤v*n:=by
    calc u*n+(n:ℤ)=(u+1)*n:=by ring
         _≤v*n:=mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg n)
  have far:∀a∈core D (Frame.scaleRect P n) s,∀b∈core D (Frame.scaleRect Q n) s,1<latticeDist a b:=by
    intro a ac b bc
    have aw:=ac.1
    have bw:=bc.1
    change P.xlo*n-s≤a.1 ∧ a.1≤P.xhi*n+s ∧ P.ylo*n-s≤a.2 ∧ a.2≤P.yhi*n+s at aw
    change Q.xlo*n-s≤b.1 ∧ b.1≤Q.xhi*n+s ∧ Q.ylo*n-s≤b.2 ∧ b.2≤Q.yhi*n+s at bw
    change 1<max (b.1-a.1).natAbs (b.2-a.2).natAbs
    rcases flat_disjoint_axis P Q vp vq off with h|h|h|h <;> have:=apart _ _ h <;> omega
  constructor
  · apply disjoint_left.mpr
    intro z a b
    have f:=far z a z b
    rw [latticeDist_self] at f
    omega
  exact fun a ac b bc e=>not_lt_of_ge (adjacent_latticeDist_le_one e) (far a ac b bc)

theorem deep_tip_scaled (D P:Rect)(d n:ℕ):
    deepTip (Frame.scaleRect D n) (Frame.scaleRect P n) (n*d)=magnify n (deepTip D P d):=by
  have line (a b t:ℤ):pushIn (a*n) (b*n) (t*n) (n*d)=pushIn a b t d*n:=by
    unfold pushIn
    push_cast
    rw [max_mul_of_nonneg _ _ (Int.natCast_nonneg n),min_mul_of_nonneg _ _ (Int.natCast_nonneg n)]
    have l:a*n+(n:ℤ)*d=(a+d)*n:=by ring
    have u:b*n-(n:ℤ)*d=(b-d)*n:=by ring
    rw [l,u]
  exact Prod.ext (line ..) (line ..)

theorem same_scaled_window (D:Rect)(a b:ℕ):Frame.scaleRect (Frame.scaleRect D a) b=Frame.scaleRect D (a*b):=by
  cases D
  simp only [Frame.scaleRect,Nat.cast_mul,mul_assoc]

#print axioms dilated_cores_apart
#print axioms deep_tip_scaled
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
