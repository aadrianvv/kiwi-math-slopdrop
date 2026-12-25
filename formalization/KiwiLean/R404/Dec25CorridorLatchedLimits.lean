import KiwiLean.R404.Dec25CorridorCofinalElbow
import KiwiLean.R404.Dec25CorridorElbowRowLabels

/-! The two coordinate descriptions of a moving latch, on the cut itself
and on the exposed lattice exit bank, have the same macroscopic limit.
The only difference between them is one lattice unit, not a tacit equality. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem latch_mesh_limits (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (c:ℕ→Site)(z:Bool→ℝ)(q:Quadrant)
    (cv:∀b,Tendsto (fun n=>(axisCoord b (c n):ℝ)/R n) atTop (𝓝 (z b)))
    (m:ℕ)(b:Bool):
    let H:=fun n=>cellsAt (R n) (1/(m:ℝ))
    let S:=fun n=>3*(H n+1)
    let target:=latchSlope (z b) (signAxis q b) m
    Tendsto (fun n=>(axisCoord b (shiftedCut (c n) q (S n)):ℝ)/R n) atTop (𝓝 target) ∧
    Tendsto (fun n=>(elbowLevels (c n) q (S n) b:ℝ)/R n) atTop (𝓝 target):=by
  let h:=fun n=>cellsAt (R n) (1/(m:ℝ))
  have one:=scaled_constant R inf 1
  have hh:=cellsAt_scaled R rp inf (p:=1/(m:ℝ)) (by positivity)
  have sh:Tendsto (fun n=>((3*(h n+1):ℕ):ℝ)/R n) atTop (𝓝 (3/(m:ℝ))):=by
    convert (hh.add one).const_mul 3 using 1
    · funext n
      simp only [←add_div,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,←mul_div_assoc,h]
    · simp [div_eq_mul_inv]
  let v:=cv b
  have add:=(cv b).add sh
  have sub:=(cv b).sub sh
  have plus:=add.add one
  rcases q with ⟨px,py⟩
  cases b <;> cases px <;> cases py <;>
    simp only [h,axisCoord,signAxis,latchSlope,elbowLevels,exitLevel,shiftedCut,
      Bool.false_eq_true,ite_true,ite_false,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one,
      add_div,sub_div,add_zero] at add sub plus ⊢ <;> first | exact ⟨add,plus⟩ | exact ⟨sub,sub⟩

def insertLevel {I:Type*}(a:ℤ)(x:I→ℤ):Option I→ℤ
  | none=>a
  | some i=>x i

theorem insertLevel_image {I:Type*}[Fintype I](a:ℤ)(x:I→ℤ):
    Finset.univ.image (insertLevel a x)=insert a (Finset.univ.image x):=by
  ext t
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · rintro ⟨(_|i),ei⟩
    · exact .inl ei.symm
    exact .inr ⟨i,ei⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact ⟨none,rfl⟩
  exact ⟨some i,rfl⟩

#print axioms latch_mesh_limits
#print axioms insertLevel_image
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
