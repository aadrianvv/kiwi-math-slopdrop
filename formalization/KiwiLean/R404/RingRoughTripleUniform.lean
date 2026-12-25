import KiwiLean.R404.RingRoughTriplePatch

/-! # Three arms anywhere on the true rough rim

Under the ordinary one-colour ring gap, the probability of three disjoint
crossings from a shrinking cap to fixed positive chord distance vanishes
uniformly on large simply connected boards. The centre is allowed to be
chosen after seeing the colours. All arm colours are included. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Finset MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer

def tripleRim {V : Set Site} (D : Pointed V) (r b : ℝ) : Set Config :=
  {ω | ∃ t : ℝ, ω ∈ D.tripleAt t r b}

theorem triple_rim_cover {V : Set Site} (D : Pointed V) {w : ℝ} (wp : 0 < w)
    {N : ℕ} (np : 0 < N) (span : 2*π ≤ (N:ℝ)*w) (r b : ℝ) :
    D.tripleRim r b ⊆ ⋃ j ∈ range N, (D.repoint ((j:ℝ)*w-π)).triplePatch π w r b := by
  rintro ω ⟨t,hit⟩
  let s := D.offset (D.edge t)
  obtain ⟨j,hj,near⟩ := interval_grid_cover 0 wp N np (D.offset_pos (D.edge t)).le
    ((D.offset_le _).trans (span.trans (le_add_of_nonneg_left le_rfl)))
  let q := s-((j:ℝ)*w-π)
  let E := D.repoint ((j:ℝ)*w-π)
  have inside : q ∈ Icc π (π+w) := by
    change |gridMark 0 w j-s| ≤ w/2 at near
    rw [abs_le] at near
    dsimp only [gridMark] at near
    dsimp only [q]
    constructor <;> linarith only [near.1,near.2]
  have same : E.tipDist q = D.tipDist t := by
    funext x
    rw [tipDist,tipDist,← E.relative_edge q,← D.relative_edge t,E.relative_dist,D.relative_dist]
    have edge : E.edge q = D.edge t := by
      unfold E q
      rw [D.repoint_edge,add_sub_cancel]
      exact D.edge_offset (D.edge_mem t)
    rw [edge]
    rfl
  refine mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,q,inside,?_⟩
  change ω ∈ E.tripleAt q r b
  rw [tripleAt,same]
  exact hit

theorem uniform_rough_three_arms (rings : RingGap) {b ε : ℝ} (bp : 0 < b) (ep : 0 < ε) :
    ∃ r M : ℝ, 0 < r ∧ ∀ {V : Set Site}, Domain V → M ≤ radius V → ∀ D : Pointed V,
      (siteLaw critical).real (D.tripleRim r b) < ε := by
  let d := min (b/3) (1/100)
  have dp : 0 < d := lt_min (by positivity) (by norm_num)
  have db : 3*d ≤ b := by linarith only [show d ≤ b/3 from min_le_left ..]
  obtain ⟨w,wp,patch⟩ := rough_triple_patch rings dp (min_le_right ..)
  obtain ⟨N,hn⟩ := exists_nat_gt (2*π/w)
  have np : 0 < N := by exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) hn)
  have span := ((div_lt_iff₀ wp).mp hn).le
  obtain ⟨r,M,rp,bound⟩ := patch (ε/2/N) (by positivity)
  refine ⟨r,M,rp,?_⟩
  intro V dom vm D
  let P := fun j : ℕ => (D.repoint ((j:ℝ)*w-π)).triplePatch π w r (3*d)
  have sub : D.tripleRim r b ⊆ D.tripleRim r (3*d) := by
    rintro ω ⟨t,hit⟩
    have low : arm V (D.tipDist t) r b ⊆ arm V (D.tipDist t) r (3*d) := by
      rintro ν ⟨x,y,hx,hy,path⟩
      exact ⟨x,y,hx,db.trans hy,path⟩
    exact ⟨t,triple_event_mono low low hit⟩
  let μ := siteLaw critical
  calc
    _ ≤ μ.real (⋃ j ∈ range N, P j) := measureReal_mono
      (sub.trans (D.triple_rim_cover wp np span r _)) (measure_ne_top _ _)
    _ ≤ ∑ j ∈ range N, μ.real (P j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ range N, (ε/2/N) := sum_le_sum (fun _ _ => bound dom vm _)
    _ = ε/2 := by rw [sum_const,card_range,nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self ep

#print axioms triple_rim_cover
#print axioms uniform_rough_three_arms
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
