import KiwiLean.R404.Dec26PhysicalHexRadius

/-! Literal dual vertices, not centers or approximate samples: a
translated triangular site with the row above/below shares the actual
vertical circumvertex (at distance exactly 1/√3) on the advertised side. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.HexRadius
open Real Set Metric HoneycombRadius

def tip (i:Site)(s:ℝ):Plane :=
  WithLp.toLp 2 ![(i.1:ℝ)+i.2/2,Real.sqrt 3*i.2/2+s/Real.sqrt 3]

theorem tipX (i:Site)(s:ℝ):X 1 (tip i s) i=0:=by
  change 1*((i.1:ℝ)+i.2/2)-((i.1:ℝ)+i.2/2)=0
  ring

theorem tipY (i:Site)(s:ℝ):Real.sqrt 3 * Y 1 (tip i s) i=s:=by
  change Real.sqrt 3*(1*(Real.sqrt 3*(i.2:ℝ)/2+s/Real.sqrt 3)-Real.sqrt 3*i.2/2)=s
  have p:(Real.sqrt 3:ℝ)≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [p]
  ring

private theorem tip_base (i:Site){s:ℝ}(p:abs s ≤ 1):tip i s∈tile 1 i:=by
  let t:=tip i s
  intro j
  let v:=j-i
  have eq:i+v=j:=by dsimp only [v];abel
  have D:=normalized_square (R:=1) zero_lt_one t i v
  have d:=at_origin (R:=1) zero_lt_one t i
  have x:X 1 t i=0:=tipX ..
  rw [eq,x,one_mul,zero_sub,neg_sq] at D
  rw [x,one_mul,zero_pow (by decide : 2≠0),zero_add] at d
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [D,d]
  apply closed_vertical
  rwa [show Real.sqrt 3*Y 1 t i=s from tipY ..]

theorem tip_on_dual_edge (i:Site){s:ℤ}(pm:s=1 ∨ s=(-1)):
    tip i s∈tile 1 i ∧ tip i s∈tile 1 (i+(0,s)):=by
  have p:abs (s:ℝ)≤1:=by rcases pm with rfl|rfl <;> norm_num
  have hb:=tip_base i p
  refine ⟨hb,?_⟩
  let t:=tip i s
  have x:X 1 t i=0:=tipX ..
  have y:Real.sqrt 3*Y 1 t i=(s:ℝ):=tipY ..
  have D:=normalized_square (R:=1) zero_lt_one t i (0,s)
  have d:=at_origin (R:=1) zero_lt_one t i
  dsimp only [Prod.fst,Prod.snd] at D
  rw [x,one_mul,zero_sub,neg_sq,vertical_square,y] at D
  rw [x,one_mul,zero_pow (by decide : 2≠0),zero_add] at d
  have same:dist t (scaled 1 (i+(0,s)))≤dist t (scaled 1 i):=by
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [D,d]
    simp only [Int.cast_zero,zero_pow (by decide : 2≠0),zero_mul,zero_add]
    nlinarith only []
  intro j
  exact same.trans (hb j)

#print axioms tip_on_dual_edge
end KiwiLean.R404.Triangular.GPSPlane.HexRadius
end
