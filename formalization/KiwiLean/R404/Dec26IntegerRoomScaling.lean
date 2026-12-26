import KiwiLean.R404.Dec25CorridorCartesianClearance
import KiwiLean.R404.Dec25CorridorCommonStarRooms

/-! Exact integer dilation with the single scaled mesh n+1, the midpoint
of a nondegenerate room and a uniform unit axis gap for disjoint closed
integer terminals. The physical diameter cutoff is applied only after
the Cartesian-coordinate conversion, not to an axial-coordinate norm. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Filter Set
open scoped Topology

abbrev mesh (n:ℕ):ℝ:=((n+1:ℕ):ℝ)
def room (D:Rect) (n:ℕ):Rect:=
  ⟨D.xlo*((n+1:ℕ):ℤ),D.xhi*((n+1:ℕ):ℤ),D.ylo*((n+1:ℕ):ℤ),D.yhi*((n+1:ℕ):ℤ)⟩
def lo (D:Rect):ℝ×ℝ:=(D.xlo,D.ylo)
def hi (D:Rect):ℝ×ℝ:=(D.xhi,D.yhi)
def mid (D:Rect):ℝ×ℝ:=(((lo D).1+(hi D).1)/2,((lo D).2+(hi D).2)/2)

theorem mesh_pos (n:ℕ):0<mesh n:=by exact_mod_cast Nat.succ_pos n
theorem mesh_inf:Tendsto mesh atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
theorem room_port (D:Rect):PortLimit mesh (room D) (lo D) (hi D):=by
  have scale (a:ℤ)(n:ℕ):(((a*((n+1:ℕ):ℤ):ℤ):ℝ)/mesh n)=(a:ℝ):=by
    rw [Int.cast_mul,Int.cast_natCast]
    exact mul_div_cancel_right₀ _ (mesh_pos n).ne'
  constructor <;> simpa only [room,lo,hi,scale] using tendsto_const_nhds

theorem room_kernel {D:Rect}(pr:D.xlo<D.xhi ∧ D.ylo<D.yhi):
    aboutKernel (mid D) (lo D) (hi D):=by
  have hx:(D.xlo:ℝ)<D.xhi:=by exact_mod_cast pr.1
  have hy:(D.ylo:ℝ)<D.yhi:=by exact_mod_cast pr.2
  dsimp [aboutKernel,mid,lo,hi];exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem room_inside {P D:Rect}(pd:P.inside D)(n:ℕ):(room P n).inside (room D n):=by
  have nz:0≤((n+1:ℕ):ℤ):=Int.natCast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right pd.1 nz,mul_le_mul_of_nonneg_right pd.2.1 nz,
    mul_le_mul_of_nonneg_right pd.2.2.1 nz,mul_le_mul_of_nonneg_right pd.2.2.2 nz⟩

theorem room_nonempty {P:Rect}(ac:P.xlo≤P.xhi ∧ P.ylo≤P.yhi)(n:ℕ):
    (room P n).sites.Nonempty:=by
  have nz:0≤((n+1:ℕ):ℤ):=Int.natCast_nonneg _
  exact ⟨((room P n).xlo,(room P n).ylo),le_rfl,mul_le_mul_of_nonneg_right ac.1 nz,
    le_rfl,mul_le_mul_of_nonneg_right ac.2 nz⟩

theorem positive_axis_gap {P Q:Rect}(pa:P.xlo≤P.xhi ∧ P.ylo≤P.yhi)
    (qa:Q.xlo≤Q.xhi ∧ Q.ylo≤Q.yhi)(apart:Disjoint P.sites Q.sites):
    AxisGap (lo P) (hi P) (lo Q) (hi Q) 1:=by
  have axis:P.xhi<Q.xlo ∨ Q.xhi<P.xlo ∨ P.yhi<Q.ylo ∨ Q.yhi<P.ylo:=by
    by_contra! h
    have hp:(max P.xlo Q.xlo,max P.ylo Q.ylo)∈P.sites:=
      ⟨le_max_left ..,max_le pa.1 h.1,le_max_left ..,max_le pa.2 h.2.2.1⟩
    exact disjoint_left.mp apart hp ⟨le_max_right ..,max_le h.2.1 qa.1,le_max_right ..,max_le h.2.2.2 qa.2⟩
  have lift {u v:ℤ}(uv:u<v):(u:ℝ)+1≤(v:ℝ):=by exact_mod_cast (show u+1≤v by omega)
  rcases axis with h|h|h|h
  · exact .inl (lift h)
  · exact .inr (.inl (lift h))
  · exact .inr (.inr (.inl (lift h)))
  exact .inr (.inr (.inr (lift h)))

#print axioms room_port
#print axioms room_kernel
#print axioms room_inside
#print axioms room_nonempty
#print axioms positive_axis_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
