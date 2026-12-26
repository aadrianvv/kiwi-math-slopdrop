import KiwiLean.R007.DiagramDegrees
import KiwiLean.R007.ThresholdGraph
import KiwiLean.R007.StrictMiddleExists
/-! Sufficiency of the Durfee cut inequalities for an actual simple graph,
by constructing a threshold majorant and transferring its edges. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
theorem graph_of_even_cuts {μ:YoungDiagram}(even:Even μ.card)(cut:GraphicCuts μ):IsGraphical μ := by
  obtain ⟨m,hm⟩:=even
  let d:=side μ
  have B:= (graphic_iff_hook_bounds μ).mp cut
  have U:=frobenius_area μ
  have K:=B d le_rfl
  change μ.card=pref (upperArm μ) d+pref (lowerLeg μ) d at U
  have S1:StrictOn (upperArm μ) d:=fun _ _ lt jd=>upperArm_strict μ lt jd
  have S2:StrictOn (lowerLeg μ) d:=fun _ _ lt jd=>lowerLeg_strict μ lt jd
  obtain ⟨c,sc,pos,C,L⟩:=middle_at_total (upperArm μ) (lowerLeg μ) d S1 S2 B m (by omega) (by omega)
  let p:Shelf d:=⟨c,fun i hi=>(upperArm_pos μ hi).trans_le (pos i),sc⟩
  have size:p.shape.card=μ.card := by
    rw [p.area_shape]
    change 2*pref c d=μ.card
    omega
  have D:Dominates p.shape μ := (dominates_at_durfee size d (by rw [p.side_shape])).mpr (by
    constructor <;> intro k kd
    · rw [frob_rows _ kd,frob_rows _ (by rw [p.side_shape]; exact kd),p.upper_pref kd]
      exact Nat.add_le_add_left (C k kd).1 _
    · rw [frob_cols _ (by rw [p.side_shape]; exact kd),frob_cols _ kd,p.lower_pref kd]
      exact Nat.add_le_add_left (C k kd).2 _)
  let N:=max p.width (μ.colLen 0)
  exact graphic_of_dominating μ p.shape N (le_max_right _ _) (p.shape_height_fits.trans (le_max_left _ _))
    ⟨p.graph N,p.degree_shape N (le_max_left _ _)⟩ size.symm D
#print axioms graph_of_even_cuts
end KiwiLean.R007