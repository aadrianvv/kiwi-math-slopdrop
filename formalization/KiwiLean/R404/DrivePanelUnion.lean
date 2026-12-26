import KiwiLean.R404.DrivePanelHit

/-! Joint avoidance of a network of terminal rectangles.
They may overlap and may have zero width. The connectedness and
the marked point are required only of the union. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {ι : Type} (P : ι → Rect)

def network (k : ℕ) (P : ι → Rect) := ⋃ i, window k (P i)

theorem network_hit (k n : ℕ) :
    hit (network k P) n = ⋃ i, hit (window k (P i)) n := by
  ext ω
  simp only [network,hit,mem_ofPred_eq,mem_image,mem_iUnion]
  grind

theorem network_close {a : ℝ} :
    nearHit (network k P) a n \ hit (network k P) n ⊆
      ⋃ i, nearHit (window k (P i)) a n \ hit (window k (P i)) n := by
  rw [network_hit]
  rintro ω ⟨⟨x,hx,near⟩,out⟩
  obtain ⟨_,⟨z,hz,rfl⟩,close⟩ := mem_thickening_iff.mp near
  obtain ⟨i,m⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,⟨x,hx,mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ m,close⟩⟩,
    fun h => out (mem_iUnion.mpr ⟨i,h⟩)⟩

variable [Fintype ι] (kp : 0 < k) (inside : ∀ i, InteriorPort k (P i))
include kp inside

theorem network_regular : Robust (network k P) (fun n => k*n) := by
  intro ε pos
  let c := (Fintype.card ι:ℝ)
  have cp : 0 < c+1 := by unfold c;positivity
  obtain ⟨a,p,cost⟩ := port_budget kp (div_pos pos cp)
  refine ⟨a,p,?_⟩
  filter_upwards [cost,eventually_gt_atTop 0] with n ok np
  obtain ⟨r,size,tiny,low⟩ := ok
  have cmp (i) : Exact.mass (nearHit (window k (P i)) a (k*n) \ hit (window k (P i)) (k*n))
      ≤ ε/(c+1) :=
    (measureReal_mono ((inside i).charged kp np size tiny)).trans (low _ (inside i))
  apply ((measureReal_mono (network_close P)).trans (measureReal_iUnion_fintype_le _)).trans
  apply (Finset.sum_le_sum (fun i _ => cmp i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ cp]
  change c*ε ≤ ε*(c+1)
  linarith

theorem network_price (conn : IsPreconnected (network k P)) (z : 0 ∈ network k P) :
    ∃ L, Tendsto (fun n => Exact.mass (⋃ i, arm k (P i) n)) atTop (𝓝 L) := by
  have good : Probe (network k P) := ⟨isCompact_iUnion (fun _ => window_compact _ _),
    conn,z,iUnion_subset fun i => (inside i).sub kp⟩
  have high : Tendsto (fun n => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n kp) tendsto_id
  obtain ⟨L,hL⟩ := good.price high (network_regular P kp inside)
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  rw [network_hit]
  exact congrArg Exact.mass (iUnion_congr fun i => (inside i).hit_eq kp np)

#print axioms network_price

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
