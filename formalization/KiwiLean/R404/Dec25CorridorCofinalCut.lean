import KiwiLean.R404.Dec25CorridorPhysicalCutPrice
import KiwiLean.R404.Dec25CorridorPhysicalScales
import KiwiLean.R404.Dec25CorridorCofinalRails

/-! No probabilistic input is needed to place every seam on a sequence
of actual meshes. Its rails may be at any two fixed separated levels
outside the finitely many physical longitudinal boundaries. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Real Set
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem fixed_rail_clear {I:Type*}[Fintype I](R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x:ℕ→I→ℤ)(v:I→ℝ)(levels:∀i,Tendsto (fun n=>(x n i:ℝ)/R n) atTop (𝓝 (v i)))
    (c:ℕ→ℤ)(z:ℝ)(cg:Tendsto (fun n=>(c n:ℝ)/R n) atTop (𝓝 z))(away:∀i,z≠v i):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      offLevels (Finset.univ.image (x n)) (c n) (cellsAt (R n) (1/(m:ℝ))+1):=by
  have inv:Tendsto (fun m:ℕ=>1/(m:ℝ)) atTop (𝓝 0):=by
    have q:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [one_div] using q
  have all:∀ᶠ m:ℕ in atTop,∀i,1/(m:ℝ) < |z-v i|:=
    Filter.eventually_all.mpr fun i=>inv.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr (away i)))
  filter_upwards [all] with m good
  apply off_levels_cofinally R rp x v levels c z cg _ _ _ good
  have h:=cellsAt_scaled R rp inf (p:=1/(m:ℝ)) (by positivity)
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using h.add (scaled_constant R inf 1)

theorem cofinal_cut_frames {I:Type*}[Fintype I](R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D P Q:ℕ→Set Site)(x:ℕ→I→ℤ)(v:I→ℝ)(Y:ℕ→Finset ℤ)
    (levels:∀i,Tendsto (fun n=>(x n i:ℝ)/R n) atTop (𝓝 (v i)))
    {l u a b B:ℝ}(lu:l < u)(bp:0 < B)(A:ℕ)(span:b < a-1+(A:ℝ))
    (noL:∀i,l≠v i)(noU:∀i,u≠v i)
    (fixed:∀ᶠ n in atTop,let X:=Finset.univ.image (x n)
      FixedBy X (Y n) (D n) ∧ FixedBy X (Y n) (P n) ∧ FixedBy X (Y n) (Q n))
    (bounds:∀ᶠ n in atTop,∀z∈D n,a≤(z.2:ℝ)/R n ∧ (z.2:ℝ)/R n≤b)
    (sep:∀ᶠ n in atTop,∀p∈P n,∀q∈Q n,2*B < (latticeDist p q:ℝ)/R n):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      CutFrame ⌊l*R n⌋ ⌊u*R n⌋ ⌊(a-1)*R n⌋ (cellsAt (R n) (1/(m:ℝ)^9)) (cellsAt (R n) (1/(m:ℝ)))
        (cellsAt (R n) B) (A*m^9) (Finset.univ.image (x n)) (Y n) (D n) (P n) (Q n):=by
  let L:=fun n=>⌊l*R n⌋
  let U:=fun n=>⌊u*R n⌋
  have Llim:=floor_signed_scaled R rp inf l
  have Ulim:=floor_signed_scaled R rp inf u
  filter_upwards [fixed_rail_clear R rp inf x v levels L l Llim noL,
    fixed_rail_clear R rp inf x v levels U u Ulim noU,
    physical_rates bp (sub_pos.mpr lu),eventually_gt_atTop (0:ℕ)] with m goodL goodU rates positive
  let r:=fun n=>cellsAt (R n) (1/(m:ℝ)^9)
  let h:=fun n=>cellsAt (R n) (1/(m:ℝ))
  have rr:=cellsAt_scaled R rp inf rates.1.le
  have hh:=cellsAt_scaled R rp inf (rates.1.trans rates.2.1).le
  have gap:∀ᶠ n in atTop,(r n:ℤ)+(h n+1:ℕ) < U n-L n:=by
    have right:=Ulim.sub Llim
    have left:=rr.add (hh.add (scaled_constant R inf 1))
    have lt:1/(m:ℝ)^9+(1/m+0) < u-l:=by simpa only [add_zero] using rates.2.2.2
    filter_upwards [left.eventually_lt right lt] with n ok
    change (r n:ℝ)/R n+((h n:ℝ)/R n+1/R n) < (U n:ℝ)/R n-(L n:ℝ)/R n at ok
    rw [←add_div,←add_div,←sub_div] at ok
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp ok
  filter_upwards [gap,goodL,goodU,fixed,bounds,sep,physical_row_span R rp inf a b A m positive span,
    ordered_scales R rp inf rates.1 rates.2.1 rates.2.2.1] with n gap gl gu sets room separated row sizes
  refine ⟨sizes.2.1,by have f:=sizes.2.2.1; omega,sizes.2.2.2.2,sizes.1,gap,?_,sets.1,sets.2.1,sets.2.2,?_,
    phys_bank_gap (rp n) bp.le separated⟩
  · intro j
    cases j
    · exact gu
    exact gl
  intro z zd
  exact row z.2 (room z zd).1 (room z zd).2

#print axioms fixed_rail_clear
#print axioms cofinal_cut_frames
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end


