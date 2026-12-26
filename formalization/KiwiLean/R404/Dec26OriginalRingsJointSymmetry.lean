import KiwiLean.R404.Dec26OriginalRingsSquarePrice

/-! No assumption that overlapping square crossings are independent:
given any symmetric collection of genuine disks, their *whole* joint
law is invariant under simultaneous complementation. Every self-dual
decision of that vector (including a tie-free majority) is exactly
fair under the actual annular conditioning. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory KiwiLean.R398.Arm
open scoped Classical

def squareBits {I:Type*}(a:I→ℤ)(w:I→ℕ)(u:Config)(i:I):Bool:=
  decide (u∈horizontalRect (a i) (a i) (w i) (w i))
theorem reflected_square_bits {I:Type*}(a:I→ℤ)(w:I→ℕ)(wp:∀i,0<w i)(u:Config):
    squareBits a w (dualMirror u)=fun i=>!(squareBits a w u i):=by
  funext i
  have inv:dualMirror u∈horizontalRect (a i) (a i) (w i) (w i) ↔
      u∉horizontalRect (a i) (a i) (w i) (w i):=Set.ext_iff.mp (genuine_square_dual (a i) (wp i)) u
  change decide (_) = !decide (_)
  calc _ = decide (u∉horizontalRect (a i) (a i) (w i) (w i)) := Bool.decide_congr inv
       _ = _ := by by_cases hit:u∈horizontalRect (a i) (a i) (w i) (w i) <;> simp [hit]

private theorem measurable_square_bits {I:Type*}(a:I→ℤ)(w:I→ℕ):Measurable (squareBits a w):=by
  apply Measurable.of_eval
  intro i
  let E:=horizontalRect (a i) (a i) (w i) (w i)
  have eqn:(fun u=>squareBits a w u i)=(fun u=>if u∈E then true else false):=by
    funext u;change decide (u∈E)=(if u∈E then true else false)
    by_cases hit:u∈E <;> simp [hit]
  rw [eqn]
  exact Measurable.ite ((local_horizontalRect ..).measurableSet (axisRectangle_finite ..)) measurable_const measurable_const

theorem original_ring_joint_symmetry {I:Type*}[Fintype I](a:I→ℤ)(w:I→ℕ)(wp:∀i,0<w i)
    (test:(I→Bool)→Prop)(R:ℝ)(s:ℕ)(A:Finset Site)(symmetric:∀i∈A,mirrorSite i∈A):
    (siteLaw critical).real (genuineDiskRings R s A∩{u|test (squareBits a w u)})=
      (siteLaw critical).real (genuineDiskRings R s A∩{u|test (fun i=>!squareBits a w u i)}):=by
  have inv: dualMirror ⁻¹' (genuineDiskRings R s A∩{u|test (squareBits a w u)})=
      genuineDiskRings R s A∩{u|test (fun i=>!squareBits a w u i)}:=by
    rw [preimage_inter,genuine_ring_mirrored symmetric]
    congr 1
    ext z;change test (_) ↔ test (_)
    rw [reflected_square_bits a w wp z]
  have h:=dualMirror_all_masses (genuineDiskRings R s A∩{u|test (squareBits a w u)})
  rw [inv] at h
  exact h.symm

theorem selfdual_crossing_program_exact {I:Type*}[Fintype I](a:I→ℤ)(w:I→ℕ)(wp:∀i,0<w i)
    (test:(I→Bool)→Prop)(selfdual:∀b,test (fun i=>!b i)↔¬test b)
    (R:ℝ)(s:ℕ)(A:Finset Site)(symmetric:∀i∈A,mirrorSite i∈A):
    2*(siteLaw critical).real (genuineDiskRings R s A∩{u|test (squareBits a w u)})=
      (siteLaw critical).real (genuineDiskRings R s A):=by
  apply mirrored_partition_half _ _ (genuine_ring_mirrored symmetric ..) ?_ ((Set.to_countable {b:I→Bool|test b}).measurableSet.preimage (measurable_square_bits a w))
  ext u;change test (squareBits a w (dualMirror u)) ↔ ¬test (squareBits a w u)
  rw [reflected_square_bits a w wp]
  exact selfdual _

#print axioms original_ring_joint_symmetry
#print axioms selfdual_crossing_program_exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
