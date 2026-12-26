import KiwiLean.R404.DriveArcContact
import KiwiLean.R404.DriveArcRegular

/-! Allocate the terminal perturbation cost to an arbitrary finite
family of interior ports. Only one common west shore is wired. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom GPSPlane
theorem budget (kp : 0 < k) {ε : ℝ} (pos : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∃ r : ℕ, r ≤ n ∧ 2*(d*(k*n:ℕ)) ≤ r ∧
      ∀ P Q : Rect, InteriorPort k P → Q.inside (board k) → Active Q → Disjoint P.sites Q.sites →
        Exact.mass (Exact.loss (stretch (board k) n) (stretch P n) (stretch Q n) r) ≤ ε := by
  obtain ⟨m,mp,cost⟩ := ((eventually_ge_atTop (2:ℕ)).and (cheap (board k) pos)).exists
  have two : (2:ℝ) ≤ m := by exact_mod_cast mp
  have p : 0 < 1/(m:ℝ) := by positivity
  have q : (1:ℝ)/m ≤ 1/2 := by gcongr
  let d := (1/(m:ℝ))/(4*k)
  have dp : 0 < d := by unfold d;positivity
  have low := (cellsAt_scaled meshRadius mesh_pos mesh_big p.le).eventually_const_lt (half_lt_self p)
  refine ⟨d,dp,?_⟩
  filter_upwards [cost,low,eventually_gt_atTop (0:ℕ)] with n good lower np
  let r := cellsAt (meshRadius n) (1/(m:ℝ))
  have floor : (r:ℝ) ≤ meshRadius n * (1/(m:ℝ)) :=
    Nat.floor_le (mul_nonneg (mesh_pos n).le p.le)
  have one : (1:ℝ) ≤ n := by exact_mod_cast np
  have upper : (r:ℝ) ≤ n := floor.trans
    ((mul_le_mul_of_nonneg_left q (mesh_pos n).le).trans (by unfold meshRadius;linarith))
  have tiny : 2*(d*(k*n:ℕ)) ≤ r := by
    apply le_trans _ ((lt_div_iff₀ (mesh_pos n)).mp lower).le
    have eq : 2*(d*(k*n:ℕ)) = 1/(m:ℝ)/2*n := by
      unfold d
      push_cast
      field_simp
      norm_num
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by unfold meshRadius;linarith) (half_pos p).le
  refine ⟨r,by exact_mod_cast upper,tiny,?_⟩
  intro P Q pin sub active sep
  apply good _ _ (scale_inside pin.inside _) (scale_inside sub _)
    (pin.active.at_scale _) (active.at_scale _)
  intro x hx y hy
  exact (stretch_gap sep np hx hy).trans (by omega)

variable {ι : Type} (ports : ι → Rect) (W : ℕ → Set Site)

theorem network_hit (k n : ℕ) :
    hit W (network k ports) n = ⋃ i, hit W (window k (ports i)) n := by
  ext ω
  simp only [network,hit,mem_ofPred_eq,mem_image,mem_iUnion]
  grind

theorem network_close {d : ℝ} :
    near W (network k ports) d n \ hit W (network k ports) n ⊆
      ⋃ i, near W (window k (ports i)) d n \ hit W (window k (ports i)) n := by
  rw [network_hit]
  rintro ω ⟨⟨x,hx,near⟩,out⟩
  obtain ⟨_,⟨z,hz,rfl⟩,close⟩ := mem_thickening_iff.mp near
  obtain ⟨i,m⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨i,⟨x,hx,mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ m,close⟩⟩,
    fun h => out (mem_iUnion.mpr ⟨i,h⟩)⟩

theorem robust [Fintype ι] {δ : ℝ} (s : Wide δ k a b) (inside : ∀ i, InteriorPort k (ports i)) :
    Robust (source k a b) (network k ports) (fun n => k*n) := by
  intro ε pos
  let c := (Fintype.card ι:ℝ)
  have cp : 0 < c+1 := by unfold c;positivity
  obtain ⟨d,p,cost⟩ := budget s.kp (div_pos pos cp)
  have large : Tendsto (fun n => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n s.kp) tendsto_id
  refine ⟨d,p,?_⟩
  filter_upwards [cost,eventually_gt_atTop 0,large.eventually s.near] with n ok np run
  obtain ⟨r,size,tiny,low⟩ := ok
  have cmp (i) : Exact.mass (near (source k a b) (window k (ports i)) d (k*n) \
      hit (source k a b) (window k (ports i)) (k*n)) ≤ ε/(c+1) :=
    (measureReal_mono (charged s (inside i) run.1 np size tiny)).trans
      (low _ _ (inside i) s.inside s.active (s.sep (inside i)))
  apply ((measureReal_mono (network_close ports _)).trans (measureReal_iUnion_fintype_le _)).trans
  apply (Finset.sum_le_sum (fun i _ => cmp i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ cp]
  change c*ε ≤ ε*(c+1)
  linarith

#print axioms robust

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
