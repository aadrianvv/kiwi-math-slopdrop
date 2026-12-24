import KiwiLean.R404.PivotalTrace

/-! # A straight initial lattice leg and its continuation

The initial leg is chosen on one of the lattice axes. At the join
its chart margin dominates the mesh. The continuation therefore
starts at exactly the last site and retains the half-plane condition. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

variable {V : Set Site} {D : DiskMap V} {d b : ℂ} {h M : ℝ} {v : Site}

theorem axis_leg (du : ‖d‖ = 1) (vu : ‖center v‖ = 1)
    (direction : 1/4 ≤ along d (center v)) (top : radius V ≤ M)
    (hs : h ≤ 1) (mesh : D.Mesh (h/16)) {n : ℕ} (np : 1 ≤ n)
    (size : (n:ℝ) ≤ legRatio * radius V) :
    n • v ∈ track D d b h M v ∧ (n:ℝ) / radius V / 8 ≤ along d (D.project (center (n • v))) ∧
    ‖D.project (center (n • v))‖ ≤ 1/10 := by
  let z := center (n • v)
  have s : ‖z‖ = (n:ℝ) := by
    unfold z
    rw [center_nsmul,norm_smul,vu,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have rp := D.pos
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  obtain ⟨inside,close,small⟩ := leg_error D (s.trans_le size)
  rw [s] at close
  have mem : n • v ∈ V := by
    by_contra no
    exact tile_outside no (center_tile _) inside
  have div : z / (radius V:ℂ) = ((n:ℝ) / radius V) • center v := by
    unfold z
    rw [center_nsmul,Complex.real_smul,Complex.real_smul,Complex.ofReal_div]
    ring
  have dp := div_pos pos rp
  have a : (n:ℝ) / radius V / 8 ≤ along d (D.project z) := by
    have le := along_dist du (z / (radius V:ℂ)) (D.project z)
    rw [dist_comm,div,along_smul] at le
    rw [div] at close
    linarith only [close,le,mul_le_mul_of_nonneg_left direction dp.le,dp]
  refine ⟨⟨mem,?_,by change 0 < along d (D.project z);linarith only [dp,a],
    Or.inr ⟨n,np,rfl⟩,?_⟩,a,small⟩
  · have mp := rp.trans_le top
    have le : radius V ≤ accessBound M h := by
      unfold accessBound
      linarith only [top,mul_pos mp (exp_pos (-1024*log (accessDepth h)))]
    change ‖z‖ ≤ _
    unfold legRatio at size
    linarith only [le,s,size,rp]
  intro y e
  have near := mesh _ mem _ (middle_tile e.adj) _ (center_tile _)
  have tri := dist_triangle (D.project (middle (n • v) y)) (D.project z) 0
  rw [dist_zero_right,dist_zero_right,exposed_unit D e] at tri
  change dist _ (D.project z) ≤ _ at near
  exact False.elim (by linarith only [near,small,tri,hs])

theorem axis_walk {T : Set Site} (adj : adjacent 0 v) {N : ℕ} (pos : 1 ≤ N)
    (ok : ∀ i : ℕ, 1 ≤ i → i ≤ N → i • v ∈ T) : Walk T v (N • v) := by
  induction N, pos using Nat.le_induction with
  | base => simpa only [one_smul] using Walk.refl (ok 1 le_rfl le_rfl)
  | succ n np ih =>
    refine (ih (fun i ip ine => ok i ip (Nat.le_succ_of_le ine))).tail ?_ (ok _ (by omega) le_rfl)
    rw [succ_nsmul]
    simpa only [add_zero] using (adjacent_add_left_iff (n • v) 0 v).mpr adj

theorem single_track (du : ‖d‖ = 1) (bu : ‖b‖ = 1)
    (adj : adjacent 0 v) (vu : ‖center v‖ = 1)
    (direction : 1/4 ≤ along d (center v)) (top : radius V ≤ M)
    (large : 2 ≤ legRatio * radius V) (hp : 0 < h) (hs : h ≤ legRatio/16)
    (mesh : D.Mesh (h/16)) (face : 2*h ≤ along d b) :
    ∃ i j : Site, Exposed V i j ∧ Walk (track D d b h M v) v i := by
  let N := ⌊legRatio * radius V⌋₊
  have h1 : h ≤ 1 := by unfold legRatio at hs;linarith
  have rp := D.pos
  have le : (N:ℝ) ≤ legRatio * radius V := Nat.floor_le (by linarith)
  have gt : legRatio * radius V < (N:ℝ) + 1 := Nat.lt_floor_add_one _
  have n1 : 1 ≤ N := by exact_mod_cast (show 1 ≤ (N:ℝ) by linarith)
  have leg {n : ℕ} := axis_leg (n := n) (b := b) du vu direction top h1 mesh
  obtain ⟨mem,side,small⟩ := leg n1 le
  have margin : h ≤ (N:ℝ) / radius V / 8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_div_iff₀ rp]
    linarith only [mul_le_mul_of_nonneg_right hs rp.le,large,gt]
  obtain ⟨K,conn,start,last,good⟩ := channel D top hp h1 du bu face small (margin.trans side)
  obtain ⟨i,j,e,path⟩ := track_extension hp mesh du mem conn start last good
  refine ⟨i,j,e,(axis_walk adj n1 ?_).trans path⟩
  intro n np lt
  exact (leg np ((Nat.cast_le.mpr lt).trans le)).1

#print axioms single_track
end KiwiLean.R404.Triangular.PivotalAngle
