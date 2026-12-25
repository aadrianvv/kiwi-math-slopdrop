import KiwiLean.R404.Dec25CorridorSeamTree

/-! A terminal room has at most one old cut in either direction.
With finitely many distinct physical cut coordinates and an actual moving
integer digitization of each coordinate, its Boolean cell pattern is a SINGLE
pattern for all sufficiently fine meshes, not a subsequential guess.
All coordinates, including negative values, are allowed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Set
open scoped Topology Classical

theorem floor_signed_scaled (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)(a:ℝ):
    Tendsto (fun n=>(⌊a*R n⌋:ℝ)/R n) atTop (𝓝 a):=by
  have inv:=tendsto_inv_atTop_zero.comp inf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n=>a-(R n)⁻¹) atTop (𝓝 a) by simpa only [sub_zero, Function.comp_apply] using tendsto_const_nhds.sub inv)
    tendsto_const_nhds
  · intro n
    apply (le_div_iff₀ (rp n)).mpr
    rw [sub_mul,inv_mul_cancel₀ (rp n).ne']
    linarith only [Int.lt_floor_add_one (a*R n)]
  intro n
  exact (div_le_iff₀ (rp n)).mpr (Int.floor_le _)

def axisLabel (l r x:ℝ)(v:Bool):Bool:=if x<l then false else if r<x then true else !v

theorem stable_leaf_axis (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    {l r:ℝ}(lr:l<r)(X:Finset ℝ)(left:∀a∈X,a≠l)(right:∀a∈X,a≠r)
    (simple:(levels X l r).card≤1)(L H:ℕ→ℤ)(x:ℕ→ℝ→ℤ)
    (boundL:Tendsto (fun n=>(L n:ℝ)/R n) atTop (𝓝 l))
    (boundH:Tendsto (fun n=>(H n:ℝ)/R n) atTop (𝓝 r))
    (marks:∀a∈X,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a)):
    ∃ c:ℕ→ℤ,∃ d∈Ioo l r,Tendsto (fun n=>(c n:ℝ)/R n) atTop (𝓝 d) ∧
       ∀ᶠ n in atTop,∀a∈X,∀z:ℤ,L n≤z→z≤H n→
           decide (z≤x n a)=axisLabel l r a (decide (c n<z)):=by
  let S:=levels X l r
  have choose:∃c:ℕ→ℤ,∃d∈Ioo l r,Tendsto (fun n=>(c n:ℝ)/R n) atTop (𝓝 d) ∧
      ∀a∈S,∀n,x n a=c n:=by
    by_cases non:S.Nonempty
    · obtain ⟨d,hd⟩:=non
      obtain ⟨dX,lo,hi⟩:=Finset.mem_filter.mp hd
      refine ⟨fun n=>x n d,d,⟨lo,hi⟩,marks d dX,fun a ha n=>?_⟩
      rw [Finset.card_le_one.mp simple a ha d hd]
    let d:ℝ:=(l+r)/2
    exact ⟨fun n=>⌊d*R n⌋,d,⟨by dsimp [d];linarith,by dsimp [d];linarith⟩,
      floor_signed_scaled R rp inf d,fun _ ha=>False.elim (non ⟨_,ha⟩)⟩
  obtain ⟨c,d,dc,lim,center⟩:=choose
  refine ⟨c,d,dc,lim,?_⟩
  apply (Filter.eventually_all_finset X).mpr
  intro a ha
  by_cases lo:a<l
  · filter_upwards [(marks a ha).eventually_lt boundL lo] with n small z za _
    have lt:x n a<L n:= by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp small
    simp [axisLabel,lo,show ¬z≤x n a by omega]
  by_cases hi:r<a
  · filter_upwards [boundH.eventually_lt (marks a ha) hi] with n large z _ za
    have lt:H n<x n a:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp large
    simp [axisLabel,lo,hi,show z≤x n a by omega]
  have hs:a∈S:=Finset.mem_filter.mpr ⟨ha,lt_of_le_of_ne (le_of_not_gt lo) (left a ha).symm,
    lt_of_le_of_ne (le_of_not_gt hi) (right a ha)⟩
  apply Eventually.of_forall
  intro n z _ _
  rw [center a hs n]
  by_cases q:c n<z
  · simp [axisLabel,lo,hi,q,not_le_of_gt q]
  simp [axisLabel,lo,hi,q,le_of_not_gt q]

#print axioms stable_leaf_axis
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

