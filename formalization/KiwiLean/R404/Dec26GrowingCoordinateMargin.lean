import KiwiLean.R404.Dec26ExteriorPricesScale
/-! An integer-rectangle family has an honest mesoscopic margin at
every strict ordering of its sides. A witness in arbitrarily many
enlarged dilates can be rounded to ONE original lattice point.
This remains valid for touching or one-point ports and corners. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def skimRound (e n:ℕ)(v:Site):Site:=((v.1+e)/n,(v.2+e)/n)

theorem skim_interval {e n:ℕ}(gap:2*e<n){lo hi t:ℤ}
    (l:lo*(n:ℤ)-e≤t)(h:t≤hi*(n:ℤ)+e):
    lo≤(t+e)/(n:ℤ) ∧ (t+e)/(n:ℤ)≤hi:=by
  have two:2*(e:ℤ)<(n:ℤ):=by exact_mod_cast gap
  have p:0<(n:ℤ):=by omega
  constructor
  · exact (Int.le_ediv_iff_mul_le p).mpr (by omega)
  have cut:(t+e)/(n:ℤ)<hi+1:=(Int.ediv_lt_iff_lt_mul p).mpr (by rw [add_mul,one_mul];omega)
  omega

theorem skim_rounds_common {e n:ℕ}(gap:2*e<n)(R:Rect){v:Site}
    (mem:v∈((Frame.scaleRect R n).grow e).sites):skimRound e n v∈R.sites:=by
  obtain ⟨lx,hx,ly,hy⟩:=mem
  obtain ⟨xx,xy⟩:=skim_interval gap (show R.xlo*(n:ℤ)-e≤v.1 from lx) (show v.1≤R.xhi*(n:ℤ)+e from hx)
  obtain ⟨yx,yy⟩:=skim_interval gap (show R.ylo*(n:ℤ)-e≤v.2 from ly) (show v.2≤R.yhi*(n:ℤ)+e from hy)
  exact ⟨xx,xy,yx,yy⟩

theorem clear_under_skims {V D P Q:Rect}{k e n:ℕ}(gap:2*e<n)(old:clearRoom V D P Q k)
    {V' D' P' Q':Rect}{k':ℕ}
    (v:V'.sites⊆((Frame.scaleRect V n).grow e).sites)(d:D'.sites⊆((Frame.scaleRect D n).grow e).sites)
    (p:(P'.grow k').sites⊆((Frame.scaleRect (P.grow k) n).grow e).sites)
    (q:(Q'.grow k').sites⊆((Frame.scaleRect (Q.grow k) n).grow e).sites):clearRoom V' D' P' Q' k':=by
  apply disjoint_left.mpr
  intro z a b
  have vz:=skim_rounds_common gap V (v a)
  apply (disjoint_left.mp old vz)
  rcases b with ⟨m,base⟩|⟨m,base⟩
  · exact Or.inl ⟨skim_rounds_common gap _ (p m),skim_rounds_common gap _ (d base)⟩
  exact Or.inr ⟨skim_rounds_common gap _ (q m),skim_rounds_common gap _ (d base)⟩

theorem magnify_outside_thin {n e:ℕ}(gap:e<n)(D:Rect){z:Site}(absent:z∉D.sites):
    magnify n z∉((Frame.scaleRect D n).grow e).sites:=by
  intro hit
  apply absent
  obtain ⟨a,b,c,d⟩:=hit
  have step:(e:ℤ)<(n:ℤ):=by exact_mod_cast gap
  have p:0<(n:ℤ):=by omega
  have left {lo x:ℤ}(ok:lo*n-(e:ℤ)≤x*n):lo≤x:=by
    by_contra no
    have le:=mul_le_mul_of_nonneg_right (show x+1≤lo by omega) p.le
    rw [add_mul,one_mul] at le
    omega
  have right {hi x:ℤ}(ok:x*n≤hi*n+(e:ℤ)):x≤hi:=by
    by_contra no
    have le:=mul_le_mul_of_nonneg_right (show hi+1≤x by omega) p.le
    rw [add_mul,one_mul] at le
    omega
  exact ⟨left a,right b,left c,right d⟩

theorem magnify_inside_rect {n:ℕ}(D:Rect){z:Site}(inD:z∈D.sites):magnify n z∈(Frame.scaleRect D n).sites:=by
  have p:0≤(n:ℤ):=by positivity
  exact ⟨mul_le_mul_of_nonneg_right inD.1 p,mul_le_mul_of_nonneg_right inD.2.1 p,
    mul_le_mul_of_nonneg_right inD.2.2.1 p,mul_le_mul_of_nonneg_right inD.2.2.2 p⟩

#print axioms skim_rounds_common
#print axioms clear_under_skims
#print axioms magnify_outside_thin
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
