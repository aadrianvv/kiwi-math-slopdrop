import KiwiLean.R404.Dec26HoneycombOrientedRim

/-! Synchronize the canonical honeycomb rim triangles, in their true cyclic
order, with uniformly spaced points along the four *straight* sides. This
is the vertex version of a parametrized curve bound; no selection of
nearest unordered points is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open scoped Classical

def dualAxial (t:Tri):ℝ×ℝ:=
  if t.2 then ((t.1.1:ℝ)+2/3,(t.1.2:ℝ)+2/3) else ((t.1.1:ℝ)+1/3,(t.1.2:ℝ)+1/3)

def sideSpan (D:Rect):Side→ℤ
 | .south | .north=>D.xhi-D.xlo
 | .east | .west=>D.yhi-D.ylo

def clockPoint (D:Rect)(s:Side)(n:ℤ):ℝ×ℝ:=
  let z:ℝ:=(n:ℝ)*(sideSpan D s:ℝ)/(length D s:ℝ)
  match s with
    | .south=>((D.xlo:ℝ)+z,D.ylo)
    | .east=>(D.xhi,(D.ylo:ℝ)+z)
    | .north=>((D.xhi:ℝ)-z,D.yhi)
    | .west=>(D.xlo,(D.yhi:ℝ)-z)

/-- The linear clock over 2d+1 or 2d+2 steps stays within one lattice
unit of the actual half-step index. -/
private theorem halfstep (n d m:ℤ)(hp:0<m)(hn:0≤n)(nm:n≤m)
    (len:2*d≤m)(extra:m≤2*d+2):
    let z:ℝ:=(n:ℝ)*(d:ℝ)/(m:ℝ)
    (n/2:ℤ)-1≤z ∧ z≤(n/2:ℤ)+1:=by
  have pm:0<(m:ℝ):=by exact_mod_cast hp
  have N:0≤(n:ℝ):=by exact_mod_cast hn
  have nM:(n:ℝ)≤m:=by exact_mod_cast nm
  have low:2*(d:ℝ)≤m:=by exact_mod_cast len
  have high:(m:ℝ)≤2*d+2:=by exact_mod_cast extra
  have ll:2*(n/2:ℤ)≤n:=by omega
  have hh:n≤2*(n/2:ℤ)+1:=by omega
  have ll':2*(((n/2:ℤ):ℝ))≤n:=by exact_mod_cast ll
  have hh':(n:ℝ)≤2*(((n/2:ℤ):ℝ))+1:=by exact_mod_cast hh
  constructor
  · apply (le_div_iff₀ pm).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ll') pm.le,
      mul_nonneg N (sub_nonneg.mpr high), nM]
  · apply (div_le_iff₀ pm).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh') pm.le,
      mul_nonneg N (sub_nonneg.mpr low), pm.le]

theorem clock_bounds (D:Rect)(s:Side)(n:ℤ)(w:D.xlo≤D.xhi)(h:D.ylo≤D.yhi)
    (nn:0≤n)(last:n≤length D s):
    let z:=dualAxial (knot D s n)
    let p:=clockPoint D s n
    |z.1-p.1|≤2 ∧ |z.2-p.2|≤2:=by
  let m:=length D s
  let d:=sideSpan D s
  have a:0<m:=by cases s <;> dsimp [m,length] <;> omega
  have b:2*d≤m:=by cases s <;> dsimp [d,m,sideSpan,length] <;> omega
  have c:m≤2*d+2:=by cases s <;> dsimp [d,m,sideSpan,length] <;> omega
  obtain ⟨le,ge⟩:=halfstep n d m a nn last b c
  change (((n/2:ℤ):ℝ)-1)≤(n:ℝ)*(d:ℝ)/(m:ℝ) at le
  change (n:ℝ)*(d:ℝ)/(m:ℝ)≤((n/2:ℤ):ℝ)+1 at ge
  dsimp only [m,d] at le ge
  cases s <;> by_cases ev:n%2=0 <;>
    simp [knot,ev,evenKnot,oddKnot,up,down,dualAxial,clockPoint,abs_le] <;>
    (repeat' apply And.intro) <;> linarith only [le,ge]

#print axioms clock_bounds
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end
