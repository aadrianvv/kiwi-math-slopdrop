import KiwiLean.R404.VariableArmUnion
import KiwiLean.R404.Dec23GPSPhysicalClockArms
import KiwiLean.R404.Dec23GPSLocalTileFacts
import KiwiLean.R404.TriangularReservoirScale

/-! Cover all uncollared sites with a bounded number of lattice squares
whose one-square enlargements are protected from the terminals. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Metric GPSLocal GPSQuad GPSMarks PlaneCell Pivotal
open scoped Classical

private theorem from_cyclic {w : Config} {i : Site} {k : ℕ} (a : CyclicRays w i k) :
    FourBox w i k := by
  let f : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim ![0,2] ![1,3]
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) <;> fin_cases x <;> fin_cases y <;> norm_num [f]
  let b (j) := a.ray (f j)
  refine ⟨⟨fun j => (b j).region,fun j => (b j).start,fun j => (b j).target,
    fun _ _ ne => a.disjoint (mt (@inj _ _) ne),?_,?_,fun j => (b j).far,fun j => (b j).walk⟩⟩
  · intro j q h
    obtain ⟨_,col,hb⟩ := (b j).good q h
    refine ⟨?_,hb⟩
    rw [show (b j).col = Clock.parityColor true (f j) from a.ray_color _] at col
    have colors : ∀ j, Clock.parityColor true (f j) = Sum.elim (fun _ => true) (fun _ => false) j := by
      rintro (j|j) <;> fin_cases j <;> norm_num [f,Clock.parityColor]
    rw [colors] at col
    cases j <;> exact col
  intro j
  unfold b
  rw [a.ray_start]
  exact adjacent_latticeDist_le_one (adjacent_starRay _ _)


private theorem mesh_key {k M : ℕ} (kp : 1 ≤ k) {x : ℤ} (b : x.natAbs ≤ M*k) :
    (x/k).natAbs ≤ M ∧ (x - (k:ℤ)*(x/k)).natAbs ≤ k := by
  have pos : 0 < (k:ℤ) := by omega
  have lo : -(M:ℤ) ≤ x/k := (Int.le_ediv_iff_mul_le pos).mpr (by
    rw [neg_mul, ← Nat.cast_mul]; omega)
  have hi : x/k < (M:ℤ)+1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by
    rw [add_mul,one_mul,← Nat.cast_mul]; omega)
  have := Int.emod_nonneg x pos.ne'
  have := Int.emod_lt_of_pos x pos
  have := Int.emod_add_mul_ediv x k
  omega

private theorem mesh_cover (U : Finset Site) {k M : ℕ} (kp : 1 ≤ k)
    (bound : ∀ i ∈ U, siteRadius i ≤ M*k) :
    ∃ B : Finset Site, B.card ≤ (2*M+1)^2 ∧ U ⊆ armSquares B k ∧
      ∀ z ∈ B, ∃ i ∈ U, i ∈ boxAround z k := by
  let L := (finite_boxAround 0 M).toFinset
  let c (i : Site) : Site := (k*i.1,k*i.2)
  let B := (L.image c).filter (fun z => ∃ i ∈ U, i ∈ boxAround z k)
  refine ⟨B,?_,?_,fun _ h => (Finset.mem_filter.mp h).2⟩
  · have card : L.card = (2*M+1)^2 := by rw [← ncard_boxAround,Set.ncard_eq_toFinset_card _ (finite_boxAround ..)]
    exact (Finset.card_filter_le ..).trans (Finset.card_image_le.trans_eq card)
  intro i hi
  have b := max_le_iff.mp (bound i hi)
  obtain ⟨lx,dx⟩ := mesh_key kp b.1
  obtain ⟨ly,dy⟩ := mesh_key kp b.2
  let j : Site := (i.1/k,i.2/k)
  have hj : j ∈ L := by
    rw [show L = _ from rfl,Set.Finite.mem_toFinset]
    change latticeDist 0 j ≤ M
    rw [latticeDist,sub_zero]
    exact max_le lx ly
  have hz : i ∈ boxAround (c j) k := max_le dx dy
  exact mem_armSquares.mpr ⟨c j,Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem c hj,i,hi,hz⟩,hz⟩

private theorem guard_extract {R r : ℝ} (rp : 0 < R) (Q : Quad Plane) {k : ℕ} (kp : 2 ≤ k)
    (fine : (4/3 + 2*((3*k+1:ℕ):ℝ))/R < r/2)
    {i j z : Site} (hi : i ∈ around rp Q) (unc : ¬tile R i ⊆ collar Q r)
    (iz : i ∈ boxAround z k) (jz : j ∈ boxAround z k) :
    pivotal (tubeEvent R r Q) j ⊆ {ω | FourBox ω j k} := by
  intro w piv
  obtain ⟨room,away⟩ := protected_box rp hi unc fine
  have sub : boxAround j (k+1) ⊆ boxAround i (3*k+1) := by
    intro y hy
    have d := latticeDist_triangle i z j
    rw [latticeDist_comm i z] at d
    have := latticeDist_triangle i j y
    change latticeDist z i ≤ k at iz
    change latticeDist z j ≤ k at jz
    change latticeDist j y ≤ k+1 at hy
    change latticeDist i y ≤ 3*k+1
    omega
  obtain ⟨yes,no⟩ := oriented_pivot piv
  exact from_cyclic (protected_cyclic_pivot kp (sub.trans room) (away.mono_left sub) yes no).some

theorem guard_net (Q : Quad Plane) {r : ℝ} (pos : 0 < r) :
    ∃ C : ℕ, ∀ᶠ R : ℝ in atTop, ∀ rp : 0 < R, ∃ (centers : Finset Site) (k : ℕ),
      centers.card ≤ C ∧ 1 ≤ k ∧ (k:ℝ) ≤ R ∧
      (∀ i ∈ around rp Q, ¬tile R i ⊆ collar Q r → i ∈ armSquares centers k) ∧
      (∀ i ∈ armSquares centers k, pivotal (tubeEvent R r Q) i ⊆ {ω | FourBox ω i k}) := by
  have HC : IsCompact (rectangle Q) := coe_rectK Q ▸ (rectK Q).isCompact
  obtain ⟨B,hB⟩ := HC.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let L := 2*(max B 0 + 1)
  have Lp : 0<L := by dsimp [L]; linarith only [le_max_right B 0]
  let a := min 1 (r/32)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (2*L/a)
  refine ⟨(2*M+1)^2,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (4/a)] with R r1 scale
  intro rp
  let k := ⌊a*R⌋₊
  have big : 4 ≤ a*R := by rw [mul_comm]; exact (div_le_iff₀ ap).mp scale
  have ku : (k:ℝ) ≤ a*R := Nat.floor_le (by positivity)
  have kl : a*R < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have kp : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  have kr : (k:ℝ) ≤ R := ku.trans (mul_le_of_le_one_left rp.le (min_le_left ..))
  have fine : (4/3 + 2*((3*k+1:ℕ):ℝ))/R < r/2 := by
    rw [div_lt_iff₀ rp]
    push_cast
    linarith only [big,ku,mul_le_mul_of_nonneg_right (show a ≤ r/32 from min_le_right ..) rp.le]
  let U := (around rp Q).filter (fun i => ¬tile R i ⊆ collar Q r)
  have bound (i : Site) (hi : i ∈ U) : siteRadius i ≤ M*k := by
    obtain ⟨u,uq,ut⟩ : (rectangle Q ∩ tile R i).Nonempty := by
      simpa only [around,Set.Finite.mem_toFinset,mem_ofPred_eq] using (Finset.mem_filter.mp hi).1
    have d := dist_to_equilateralVoronoi_center_le rp ut
    have hu : ‖u‖≤B := hB u uq
    have H := dist_triangle (scaled R i) u 0
    rw [dist_zero_right,dist_zero_right,dist_comm (scaled R i) u,norm_scaled_eq rp] at H
    have inv : R⁻¹≤1 := (inv_le_one₀ rp).mpr r1
    have s : euclideanRadius i / R≤ max B 0 + 1 :=
      by nlinarith only [H,d,hu,le_max_left B 0,inv]
    have w : (siteRadius i:ℝ)≤L*R := (latticeRadius_le_twice_euclidean i).trans (by
      have c := (div_le_iff₀ rp).mp s;dsimp [L];linarith only [c])
    have b : L*R ≤ (M:ℝ)*k := by
      linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ ap).mp hM).le rp.le,
        mul_le_mul_of_nonneg_left (show a*R ≤ 2*k by linarith) (Nat.cast_nonneg (α:=ℝ) M)]
    exact_mod_cast w.trans b
  obtain ⟨centers,hc,cover,live⟩ := mesh_cover U (by omega : 1 ≤ k) bound
  refine ⟨centers,k,hc,by omega,kr,fun i hi unc => cover (Finset.mem_filter.mpr ⟨hi,unc⟩),?_⟩
  intro j hj
  obtain ⟨z,hz,jz⟩ := mem_armSquares.mp hj
  obtain ⟨i,hi,iz⟩ := live z hz
  obtain ⟨q,unc⟩ := Finset.mem_filter.mp hi
  exact guard_extract rp Q kp fine q unc iz jz

#print axioms guard_net
end KiwiLean.R404.Triangular.GPSPlane
