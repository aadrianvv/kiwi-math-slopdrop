import KiwiLean.R404.Dec26IntegerApertureBands
import KiwiLean.R404.Dec25CorridorSeparationFromLimits

/-! A single exceptional event works for both colours, all pairs of
widths simultaneously (even widths depending on the sample and mesh),
and arbitrary intermediate microscopic endpoint sets. In particular a
continuum regularity value may be chosen *after* learning the ordinary
limiting law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

def Query.envelope (Q:Query)(m n:ℕ):Set Config:=
  let r:=cellsAt (mesh n) (1/(m:ℝ))
  {z|∃b:Bool,¬(across ((room Q.domain n).sites∩{i|z i=b}) ((room Q.left n).grow r).sites
    ((room Q.right n).grow r).sites ↔ across ((room Q.domain n).sites∩{i|z i=b})
      (room Q.left n).sites (room Q.right n).sites)}

theorem small_envelope (Q:Query){ε:ℝ}(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,(siteLaw critical).real (Q.envelope m n)<ε:=by
  obtain ⟨A,sep⟩:=separated_port_limits mesh mesh_pos (room Q.left) (room Q.right)
    (lo Q.left) (hi Q.left) (lo Q.right) (hi Q.right) (room_port Q.left) (room_port Q.right)
    zero_lt_one (positive_axis_gap Q.left_active Q.right_active Q.apart)
  filter_upwards [physical_rectangle_ports mesh mesh_pos mesh_inf A
    (b:=1/4) (by norm_num) ep] with m pay
  filter_upwards [pay,sep] with n ok cut
  obtain ⟨x,lx,ux,ly,uy⟩:=room_nonempty Q.left_active n
  obtain ⟨y,ax,bx,ay,by'⟩:=room_nonempty Q.right_active n
  exact ok (room Q.domain n) (room Q.left n) (room Q.right n)
    (room_inside Q.left_inside n) (room_inside Q.right_inside n)
    (lx.trans ux) (ly.trans uy) (ax.trans bx) (ay.trans by') cut.1 cut.2.1
    (fun z hz w hw=>by simpa only [show (2:ℝ)*(1/4)=1/2 by norm_num] using cut.2.2 z hz w hw)

theorem every_adaptive_open_read (Q:Query)(m n:ℕ)(z:Config)(safe:z∉Q.envelope m n)
    (b:Bool){p q:ℝ}(pp:0<p)(pm:p≤1/(m:ℝ))(qp:0<q)(qm:q≤1/(m:ℝ)):
    z∈colourCross (room Q.domain n).sites (openPort Q.left n p) (openPort Q.right n q) b ↔
      z∈colourCross (room Q.domain n).sites (room Q.left n).sites (room Q.right n).sites b:=by
  obtain ⟨l,L⟩:=exact_aperture_band Q.left n pp pm
  obtain ⟨r,R⟩:=exact_aperture_band Q.right n qp qm
  constructor
  · intro yes
    by_contra no
    apply safe
    exact ⟨b,fun agree=>no (agree.mp (colourCross_mono L R b yes))⟩
  exact fun yes=>colourCross_mono l r b yes

theorem finite_every_width {I:Type*}[Fintype I](Q:I→Query){ε:ℝ}(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      (siteLaw critical).real (⋃i,(Q i).envelope m n)≤ε ∧
      ∀z∉⋃i,(Q i).envelope m n,∀i (b:Bool)(p q:ℝ),0<p→p≤1/(m:ℝ)→0<q→q≤1/(m:ℝ)→
        (z∈colourCross (room (Q i).domain n).sites (openPort (Q i).left n p) (openPort (Q i).right n q) b ↔
         z∈colourCross (room (Q i).domain n).sites (room (Q i).left n).sites (room (Q i).right n).sites b):=by
  let c:ℝ:=Fintype.card I
  have nc:0≤c:=Nat.cast_nonneg _
  have small:0<ε/(c+1):=by positivity
  filter_upwards [eventually_all.mpr fun i:I=>small_envelope (Q i) small] with m hm
  filter_upwards [eventually_all.mpr hm] with n hn
  constructor
  · apply (measureReal_iUnion_fintype_le _).trans
    calc _ ≤ ∑_i:I, ε/(c+1) := Finset.sum_le_sum (fun i _=>(hn i).le)
         _ = c*(ε/(c+1)) :=by simp [c]
         _ ≤ (c+1)*(ε/(c+1)) :=mul_le_mul_of_nonneg_right (by linarith) small.le
         _ = ε := by field_simp [show c+1≠0 by linarith]
  intro z good i b p q pp pm qp qm
  exact every_adaptive_open_read (Q i) m n z (fun he=>good (mem_iUnion.mpr ⟨i,he⟩)) b pp pm qp qm

#print axioms small_envelope
#print axioms every_adaptive_open_read
#print axioms finite_every_width
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
