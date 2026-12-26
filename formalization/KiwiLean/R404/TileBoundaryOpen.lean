import KiwiLean.R404.TileSmallCut

/-! A nonzero value at the origin rules out vanishing on
any open circular arc. Multiply finitely many rotations and apply
the maximum principle to the product. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

open Complex
variable {g : ℂ → ℂ} {a : ℂ}

theorem rotation (h : DiffContOnCl ℂ g (ball 0 1)) (ha : ‖a‖ = 1) :
    DiffContOnCl ℂ (fun z => g (a*z)) (ball 0 1) := by
  refine h.comp (show DiffContOnCl ℂ (fun z => a*z) (ball 0 1) from
    ⟨by fun_prop,by fun_prop⟩) ?_
  intro z hz
  simpa only [mem_ball_zero_iff,norm_mul,ha,one_mul] using (mem_ball_zero_iff.mp hz : ‖z‖ < 1)

theorem products {ι : Type*} (F : ι → ℂ → ℂ)
    (h : ∀ i, DiffContOnCl ℂ (F i) (ball 0 1)) (S : Finset ι) :
    DiffContOnCl ℂ (fun z => ∏ i ∈ S, F i z) (ball 0 1) := by
  induction S using Finset.induction_on with
  | empty => simpa using (diffContOnCl_const (𝕜 := ℂ) (c := (1:ℂ)) (s := ball (0:ℂ) 1))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact ⟨(h i).1.mul ih.1,(h i).2.mul ih.2⟩

theorem boundary_open (h : DiffContOnCl ℂ g (ball 0 1)) (nz : g 0 ≠ 0)
    {A : Set ℂ} (op : IsOpen A) (ha : ‖a‖ = 1) (hit : a ∈ A) :
    ∃ b ∈ A, ‖b‖ = 1 ∧ g b ≠ 0 := by
  let S := sphere (0:ℂ) 1
  let U := fun c : S => (fun z => c.val*z) ⁻¹' A
  have covers : S ⊆ ⋃ c, U c := by
    intro z hz
    have unit : ‖z‖ = 1 := by simpa only [S,mem_sphere,dist_zero_right] using hz
    have m : a/z ∈ S := by simp [S,ha,unit]
    exact mem_iUnion.mpr ⟨⟨a/z,m⟩,show a/z*z ∈ A by
      rwa [div_mul_cancel₀ _ (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero))]⟩
  obtain ⟨T,sub⟩ := (isCompact_sphere (0:ℂ) 1).elim_finite_subcover U
    (fun c => op.preimage (by fun_prop)) covers
  let F := fun (c : S) (z : ℂ) => g (c.val*z)
  have f (c : S) : DiffContOnCl ℂ (F c) (ball 0 1) :=
    rotation h (by simpa only [S,mem_sphere,dist_zero_right] using c.property)
  by_contra! no
  have vanish (z : ℂ) (hz : z ∈ frontier (ball 0 1)) : ‖∏ i ∈ T, F i z‖ ≤ 0 := by
    rw [frontier_ball _ one_ne_zero] at hz
    obtain ⟨c,m,k⟩ := mem_iUnion₂.mp (sub hz)
    have val := no (c.val*z) k (by
      rw [norm_mul,← dist_zero_right,mem_sphere.mp c.property,one_mul,← dist_zero_right,
        mem_sphere.mp hz])
    exact (norm_eq_zero.mpr (Finset.prod_eq_zero m (show F c z = 0 from val))).le
  have lt : 0 < ‖∏ i ∈ T, F i 0‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr (fun c _ => by simpa [F] using nz))
  exact lt.not_ge (norm_le_of_forall_mem_frontier_norm_le isBounded_ball (products F f T)
    vanish (subset_closure (mem_ball_self zero_lt_one)))

#print axioms boundary_open

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
