import KiwiLean.R404.Dec26IntegerOpenPorts

/-! No boundary slack is lost to microscopic rounding on integer
dilates. The two inclusions hold for every mesh simultaneously and
every aperture thickness, including thicknesses selected *after*
observing the configuration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology Classical

private theorem integer_axis_band (n:ℕ)(a b z:ℤ){q d:ℝ}(qp:0<q)(qd:q≤d):
    let R:=mesh n
    let N:=((n+1:ℕ):ℤ)
    let k:ℤ:=⌊R*d⌋₊
    (a*N≤z ∧ z≤b*N → (a:ℝ)-q<(z:ℝ)/R ∧ (z:ℝ)/R<(b:ℝ)+q) ∧
    ((a:ℝ)-q<(z:ℝ)/R ∧ (z:ℝ)/R<(b:ℝ)+q → a*N-k≤z ∧ z≤b*N+k):=by
  dsimp only
  have rp:=mesh_pos n
  have br:=Nat.lt_floor_add_one (mesh n*d)
  have bd:mesh n*d<(⌊mesh n*d⌋₊:ℝ)+1:=br
  have along:=mul_le_mul_of_nonneg_right qd rp.le
  constructor
  · intro ⟨hl,hu⟩
    have low:(a:ℝ)*mesh n≤z:=by
      have H:((a*((n+1:ℕ):ℤ):ℤ):ℝ)≤(z:ℝ):=by exact_mod_cast hl
      simpa only [Int.cast_mul,Int.cast_natCast] using H
    have high:(z:ℝ)≤(b:ℝ)*mesh n:=by
      have H:(z:ℝ)≤((b*((n+1:ℕ):ℤ):ℤ):ℝ):=by exact_mod_cast hu
      simpa only [Int.cast_mul,Int.cast_natCast] using H
    exact ⟨(by linarith : (a:ℝ)-q<a).trans_le ((le_div_iff₀ rp).mpr low),
      ((div_le_iff₀ rp).mpr high).trans_lt (by linarith)⟩
  rintro ⟨hl,hu⟩
  have l:=(lt_div_iff₀ rp).mp hl
  have h:=(div_lt_iff₀ rp).mp hu
  have zl:((a*((n+1:ℕ):ℤ)-z:ℤ):ℝ)<(⌊mesh n*d⌋₊:ℝ)+1:=by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    change (a:ℝ)*mesh n-z<_
    nlinarith
  have zh:((z-b*((n+1:ℕ):ℤ):ℤ):ℝ)<(⌊mesh n*d⌋₊:ℝ)+1:=by
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    change (z:ℝ)-(b:ℝ)*mesh n<_
    nlinarith
  have il:a*((n+1:ℕ):ℤ)-z<(⌊mesh n*d⌋₊:ℤ)+1:=by exact_mod_cast zl
  have ih:z-b*((n+1:ℕ):ℤ)<(⌊mesh n*d⌋₊:ℤ)+1:=by exact_mod_cast zh
  omega

theorem exact_aperture_band (P:Rect)(n:ℕ){q d:ℝ}(qp:0<q)(qd:q≤d):
    (room P n).sites⊆openPort P n q ∧
    openPort P n q⊆((room P n).grow (⌊mesh n*d⌋₊)).sites:=by
  constructor
  · rintro z ⟨l,h,L,H⟩
    rw [mem_openPort qp]
    exact ⟨(integer_axis_band n P.xlo P.xhi z.1 qp qd).1 ⟨l,h⟩,
      (integer_axis_band n P.ylo P.yhi z.2 qp qd).1 ⟨L,H⟩⟩
  intro z hz
  obtain ⟨x,y⟩:=(mem_openPort qp z).mp hz
  obtain ⟨l,h⟩:=(integer_axis_band n P.xlo P.xhi z.1 qp qd).2 x
  obtain ⟨L,H⟩:=(integer_axis_band n P.ylo P.yhi z.2 qp qd).2 y
  exact ⟨l,h,L,H⟩

#print axioms exact_aperture_band
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
