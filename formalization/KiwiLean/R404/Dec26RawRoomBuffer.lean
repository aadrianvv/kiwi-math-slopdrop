import KiwiLean.R404.Dec26BufferedIntegerRooms
import KiwiLean.R404.Dec26DilatedIntegerMesh

/-! The integer closed rectangle at floor(s*n), seen on the original
1/(n+1) grid, is an actual convergent digitization, independently of
whether that closed rectangle is the CCK minimizer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology

private theorem from_faces {R:ℕ→ℝ}(rp:∀n,0<R n)(l u:ℕ→ℤ)(a b:ℝ)
    (hl:Tendsto (fun n=>(l n:ℝ)/R n) atTop (𝓝 a))(hu:Tendsto (fun n=>(u n:ℝ)/R n) atTop (𝓝 b))
    (e:ℝ)(ep:0<e):
    ∀ᶠ n in atTop,∀i:ℤ, (a-(-e)<(i:ℝ)/R n ∧ (i:ℝ)/R n<b+(-e) → l n ≤ i ∧ i≤u n) ∧
      (l n ≤ i ∧ i≤u n→a-e<(i:ℝ)/R n ∧ (i:ℝ)/R n<b+e):=by
  filter_upwards [hl.eventually_lt_const (show a<a-(-e) by linarith),
    hl.eventually_const_lt (show a-e<a by linarith),hu.eventually_lt_const (show b<b+e by linarith),
    hu.eventually_const_lt (show b+ -e<b by linarith)] with n lip lop uop uip i
  constructor
  · intro ⟨x,y⟩
    exact ⟨by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp (lip.trans x)).le,
      by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp (y.trans uip)).le⟩
  rintro ⟨x,y⟩
  exact ⟨lop.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast x) (rp n).le),
    (div_le_div_of_nonneg_right (by exact_mod_cast y) (rp n).le).trans_lt uop⟩

theorem buffered_from_faces {R:ℕ→ℝ}(rp:∀n,0<R n)(V:ℕ→Rect)(a b:ℝ×ℝ)(h:PortLimit R V a b):
    BufferedRoom R (fun n=>(V n).sites) a b:=by
  intro e ep
  filter_upwards [from_faces rp _ _ _ _ h.xl h.xh e ep,from_faces rp _ _ _ _ h.yl h.yh e ep] with n H J
  constructor
  · rintro i ⟨x,y⟩
    obtain ⟨xl,xr⟩:=(H i.1).1 x
    obtain ⟨yl,yr⟩:=(J i.2).1 y
    exact ⟨xl,xr,yl,yr⟩
  rintro i ⟨xl,xr,yl,yr⟩
  exact ⟨(H i.1).2 ⟨xl,xr⟩,(J i.2).2 ⟨yl,yr⟩⟩

private theorem raw_face {s:ℝ}(sp:0≤s)(one:s≤1)(z:ℤ):
    Tendsto (fun n=>((z*((subMesh s n+1:ℕ):ℤ):ℤ):ℝ)/mesh n) atTop (𝓝 (s*(z:ℝ))):=by
  have eq(n:ℕ):((z*((subMesh s n+1:ℕ):ℤ):ℤ):ℝ)/mesh n=rawRate s n*(z:ℝ):=by
    simp only [Int.cast_mul,Int.cast_natCast,rawRate,mesh];ring
  simpa only [eq] using (rawRate_limit sp one).mul_const (z:ℝ)

theorem raw_submesh_buffered (D:Rect){s:ℝ}(sp:0≤s)(one:s≤1):
    BufferedRoom mesh (fun n=>(room D (subMesh s n)).sites) (s•lo D) (s•hi D):=by
  apply buffered_from_faces mesh_pos
  exact ⟨raw_face sp one _,raw_face sp one _,raw_face sp one _,raw_face sp one _⟩

#print axioms buffered_from_faces
#print axioms raw_submesh_buffered
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
