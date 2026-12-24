import KiwiLean.R404.Dec23DefectDyadicPrice
import KiwiLean.R404.Dec23SignedBoardCost
import KiwiLean.R404.TriangularRectPivotalSum

/-! A positive Russo change of the central pivotal event forces joint
pivotality in the board with both sites opened. Separate the two inner
tests from the outer four-arm test. Near a wall use a disjoint copy of
the local rectangular bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Function RectPivotal Pivotal ArmMenger
open scoped Classical

def hub (n : ℕ) : Site := (2*(n:ℤ),2*(n:ℤ))
def central (n : ℕ) : Set Config := {ω | pivotalRect (4*n) (4*n) (hub n) ω}
def changeAt (n : ℕ) (x : Site) := siteCreates (central n) x true

theorem central_reads (n : ℕ) : ReadsSites (axisRectangle 0 0 (4*n) (4*n)) (central n) := by
  intro ω ν he
  have eq (b : Bool) : update ω (hub n) b ∈ horizontalRect 0 0 (4*n) (4*n) ↔
      update ν (hub n) b ∈ horizontalRect 0 0 (4*n) (4*n) := by
    apply rect_reads
    intro x hx
    by_cases h : x = hub n
    · simp [h]
    rw [update_of_ne h,update_of_ne h,he x hx]
  exact and_congr (eq true) (not_congr (eq false))

variable {n : ℕ} {x : Site} {ω : Config} {K : ℝ} {p : Icc (0:ℝ) 1}

theorem changed_away (yes : ω ∈ changeAt n x) : hub n ≠ x := by
  intro eq
  have atHub : ∀ b : Bool, update ω (hub n) b ∈ central n ↔ ω ∈ central n := by
    intro b
    simp [central,pivotalRect]
  rw [← eq] at yes
  exact yes.2 ((atHub false).mpr ((atHub true).mp yes.1))

theorem changed_pivotal (yes : ω ∈ changeAt n x) :
    pivotalRect (4*n) (4*n) x (update ω (hub n) true) := by
  have ne := changed_away yes
  have openHub : pivotalRect (4*n) (4*n) (hub n) (update ω x true) := yes.1
  unfold pivotalRect
  rw [update_comm ne,update_comm ne]
  refine ⟨openHub.1,fun inc => yes.2 ⟨inc,fun low => openHub.2 ?_⟩⟩
  rw [update_comm ne.symm]
  apply rect_update_mono
  rw [update_comm ne]
  exact low

theorem depth_hub (n : ℕ) : nearestDepth (4*n) (4*n) (hub n) = 2*n := by
  simp only [nearestDepth,horizontalDepth,verticalDepth,leftDepth,rightDepth,bottomDepth,
    topDepth,hub]
  omega

theorem depth_hub_le {d : ℕ} (near : latticeDist (hub n) x ≤ d) :
    2*n ≤ nearestDepth (4*n) (4*n) x + d := by
  simp only [nearestDepth,horizontalDepth,verticalDepth,leftDepth,rightDepth,bottomDepth,
    topDepth,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,hub] at near ⊢
  omega

theorem central_four (np : 1 ≤ n) (yes : ω ∈ central n) :
    FourBox ω (hub n) n :=
  pivotal_four_near (by omega) (by omega) yes np (by rw [depth_hub]; omega)

private theorem update_off {x c : Site} {E : Set Config} {t : ℕ}
    (read : ReadsSites (boxAround c t) E) (away : t < latticeDist c x)
    (yes : update ω x true ∈ E) : ω ∈ E := by
  apply (read _ _ ?_).mp yes
  intro z hz
  have ne : z ≠ x := fun eq => away.not_ge (eq ▸ hz)
  exact update_of_ne ne _ _

def localFour (x : Site) (d : ℕ) : Set Config :=
  if 8 ≤ d then {ω | FourBox ω x (d/8)} else univ

def outerFour (n d : ℕ) : Set Config :=
  if 2*(d+1) ≤ n then phaseEvent 2 (hub n) (2*(d+1)) n else univ

theorem localFour_reads (x : Site) (d : ℕ) : ReadsSites (boxAround x (d/8)) (localFour x d) := by
  unfold localFour
  split
  · exact reads_fourBox _ _
  simp [ReadsSites]

theorem outerFour_reads (n d : ℕ) :
    ReadsSites (boxAround (hub n) n ∩ (boxAround (hub n) (2*(d+1)-1))ᶜ) (outerFour n d) := by
  unfold outerFour
  split
  · exact shell_reads _ _ _ _
  simp [ReadsSites]

theorem near_tests (np : 1 ≤ n) (near : 2*latticeDist (hub n) x ≤ 3*n)
    (yes : ω ∈ changeAt n x) :
    let d := latticeDist (hub n) x
    ω ∈ (localFour (hub n) d ∩ localFour x d) ∩ outerFour n d := by
  let d := latticeDist (hub n) x
  have dp : 0 < d := latticeDist_pos_of_ne (changed_away yes)
  have short : 2*d ≤ 3*n := near
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold localFour
    split
    · apply update_off (reads_fourBox _ _) (by dsimp [d] at *; omega : d/8 < latticeDist (hub n) x)
      exact pivotal_four_near (by omega) (by omega) yes.1 (by dsimp [d] at *;omega)
        (by rw [depth_hub];omega)
    exact mem_univ _
  · unfold localFour
    split
    · apply update_off (reads_fourBox _ _) (by rw [latticeDist_comm];omega : d/8 < latticeDist x (hub n))
      have room := depth_hub_le (n:=n) (x:=x) le_rfl
      exact pivotal_four_near (by omega) (by omega) (changed_pivotal yes)
        (by dsimp [d] at *;omega) (by dsimp [d] at *;omega)
    exact mem_univ _
  unfold outerFour
  split
  · rename_i h
    obtain ⟨W⟩ := central_four np yes.1
    apply (shell_reads 2 (hub n) (2*(d+1)) n (update ω x true) ω ?_).mp
    · exact ⟨recut W (by omega) h⟩
    intro z hz
    have ne : z ≠ x := by
      intro eq
      apply hz.2
      rw [eq]
      exact (show d ≤ 2*(d+1)-1 by omega)
    exact update_of_ne ne _ _
  exact mem_univ _

theorem near_product (np : 1 ≤ n) (p : Icc (0:ℝ) 1) (near : 2*latticeDist (hub n) x ≤ 3*n) :
    let d := latticeDist (hub n) x
    (siteLaw p).real (changeAt n x) ≤ (siteLaw p).real (localFour (hub n) d) *
      (siteLaw p).real (localFour x d) * (siteLaw p).real (outerFour n d) := by
  let d := latticeDist (hub n) x
  by_cases dp : 0 < d
  · apply (measureReal_mono (μ:=siteLaw p) (fun _ hz => near_tests np near hz :
      changeAt n x ⊆ (localFour (hub n) d ∩ localFour x d) ∩ outerFour n d)).trans_eq
    refine measureReal_inter_three_of_reads p (finite_boxAround ..) (finite_boxAround ..)
      ((finite_boxAround ..).subset inter_subset_left) (box_disjoint' ?_) ?_ ?_
      (localFour_reads _ _) (localFour_reads _ _) (outerFour_reads _ _)
    · dsimp [d] at *; omega
    · exact disjoint_left.mpr fun _ l r => r.2
        ((show latticeDist _ _ ≤ d/8 from l).trans (by omega))
    · apply disjoint_left.mpr
      intro z a v
      have up := latticeDist_triangle (hub n) x z
      have low : latticeDist x z ≤ d/8 := a
      exact v.2 (show latticeDist (hub n) z ≤ 2*(d+1)-1 by dsimp [d] at *; omega)
  have empty : changeAt n x = ∅ :=
    eq_empty_of_forall_notMem fun _ yes => dp (latticeDist_pos_of_ne (changed_away yes))
  rw [empty,measureReal_empty]
  exact mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg

theorem far_product (np : 4 ≤ n) (H : RectArmPower p (4*n) K)
    (board : x ∈ axisRectangle 0 0 (4*n) (4*n)) (far : 3*n < 2*latticeDist (hub n) x) :
    (siteLaw p).real (changeAt n x) ≤ K * ((n/4:ℕ):ℝ)^(-(5/4:ℝ)) *
      rectMajorant (4*n) (4*n) K x := by
  obtain ⟨G,sub,read,pay⟩ := RectArmPower.local_pivotal_bound
    (w:=4*n) (h:=4*n) (by simpa only [max_self] using H)
    (by omega) (by omega) (by omega) (by omega) board
  have inc : changeAt n x ⊆ {ω | FourBox ω (hub n) (n/4)} ∩ G := by
    intro ω hit
    refine ⟨?_,update_off read (by rw [latticeDist_comm];omega) (sub (changed_pivotal hit))⟩
    apply update_off (reads_fourBox _ _) (by omega : n/4 < latticeDist (hub n) x)
    exact pivotal_four_near (by omega) (by omega) hit.1 (by omega) (by rw [depth_hub];omega)
  apply (measureReal_mono inc).trans
  rw [measureReal_inter_of_reads p (finite_boxAround ..) (finite_boxAround ..)
    (box_disjoint' (by omega)) (reads_fourBox _ _) read]
  have kp := H.constant
  exact mul_le_mul (H.four _ _ (by omega) (by omega)) pay measureReal_nonneg (by positivity)

#print axioms near_product
#print axioms far_product
end KiwiLean.R404.Triangular.Nolin.Gates
