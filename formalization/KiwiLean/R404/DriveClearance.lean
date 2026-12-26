import KiwiLean.R404.DriveDomainTest

/-! The clearance of a compact connected probe containing
the marked point is continuous for pointed kernel convergence.
Here clearance is truncated at one, and is zero for failed containment. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def clearance (K D : Set ℂ) : ℝ :=
  sSup {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ thickening r K ⊆ D}

private theorem zero_mem_radii (K D : Set ℂ) :
    (0:ℝ) ∈ {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ thickening r K ⊆ D} :=
  ⟨⟨le_rfl,zero_le_one⟩,by rw [thickening_of_nonpos le_rfl];exact empty_subset _⟩

theorem clearance_ge {K D : Set ℂ} {r : ℝ} (p : 0 ≤ r) (s : r ≤ 1) (inward : thickening r K ⊆ D) :
    r ≤ clearance K D :=
  le_csSup (show BddAbove {r : ℝ | r ∈ Icc (0:ℝ) 1 ∧ thickening r K ⊆ D} from
    ⟨1,fun _ h => h.1.2⟩) ⟨⟨p,s⟩,inward⟩

theorem clearance_unit (K D : Set ℂ) : clearance K D ∈ Icc (0:ℝ) 1 :=
  ⟨clearance_ge le_rfl zero_le_one (zero_mem_radii K D).2,
    csSup_le ⟨_,zero_mem_radii K D⟩ (fun _ h => h.1.2)⟩

theorem fits_of_lt_clearance {K D : Set ℂ} {r : ℝ} (low : r < clearance K D) :
    thickening r K ⊆ D := by
  obtain ⟨t,⟨_,ht⟩,rt⟩ := exists_lt_of_lt_csSup ⟨_,zero_mem_radii K D⟩ low
  exact (thickening_mono rt.le _).trans ht

theorem connected_thickening {K : Set ℂ} (conn : IsPreconnected K) (z : 0 ∈ K)
    {r : ℝ} (rp : 0 < r) : IsPreconnected (thickening r K) := by
  have eq : thickening r K = ⋃ x : K, K ∪ ball x.val r := by
    ext y
    rw [mem_thickening_iff,mem_iUnion]
    constructor
    · rintro ⟨x,hx,near⟩
      exact ⟨⟨x,hx⟩,Or.inr near⟩
    rintro ⟨x,h|h⟩
    · exact ⟨y,h,by rwa [dist_self]⟩
    exact ⟨_,x.property,h⟩
  rw [eq]
  apply isPreconnected_iUnion (s:=fun x : K => K ∪ ball x.val r) ⟨0,mem_iInter.mpr fun _ => Or.inl z⟩
  exact fun x => conn.union _ x.property (mem_ball_self rp) (convex_ball _ _).isPreconnected

theorem clearance_test {K : Set ℂ} (comp : IsCompact K) (conn : IsPreconnected K)
    (z : 0 ∈ K) : DomainTest (clearance K) := by
  refine ⟨clearance_unit K,?_⟩
  rintro A D ⟨_,_,_,ex,upper⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases neg : a < 0
    · exact .of_forall fun n => neg.trans_le (clearance_unit _ _).1
    obtain ⟨b,ab,bs⟩ := exists_between ha
    obtain ⟨r,br,rs⟩ := exists_between bs
    have bp := (not_lt.mp neg).trans_lt ab
    have sub := (cthickening_subset_thickening' (bp.trans br) br K).trans
      (fits_of_lt_clearance rs)
    filter_upwards [ex _ comp.cthickening sub] with n hn
    exact ab.trans_le (clearance_ge bp.le (bs.le.trans (clearance_unit _ _).2)
      ((thickening_subset_cthickening _ _).trans hn))
  intro b hb
  by_contra no
  obtain ⟨i,inc,big⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  obtain ⟨a,ha,ab⟩ := exists_between hb
  have ap := (clearance_unit K D).1.trans_lt ha
  have low (n) : a < clearance K (A (i n)) := ab.trans_le (not_lt.mp (big n))
  have sub : thickening a K ⊆ D := upper i inc.tendsto_atTop _ isOpen_thickening
    (connected_thickening conn z ap) (mem_thickening_iff.mpr ⟨0,z,by rwa [dist_self]⟩)
    (fun _ _ h => .of_forall fun n => h.trans (fits_of_lt_clearance (low n)))
  exact ha.not_ge (clearance_ge ap.le ((low 0).le.trans (clearance_unit _ _).2) sub)

#print axioms clearance_test

end
end KiwiLean.R404.Triangular.Drive
