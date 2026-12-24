import KiwiLean.R404.GateCutGrid

/-! If two paths of opposite colours approach each other near a
fixed square cut, each supplies two arms in one of the cut balls.
The quantitative critical estimate then leaves separated paths
throughout an entire boundary band. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Pivotal
open Clock
open scoped Classical

def separated (R m : ℕ) : Set Config :=
  {ω | ∃ A : Threads ω {z | latticeDist 0 z = R},
    (∀ i, A.region i ⊆ boxAround 0 R) ∧
    ∀ i j, parityColor A.first i ≠ parityColor A.first j →
      ∀ x ∈ A.region i, R ≤ latticeDist 0 x + m → ∀ y ∈ A.region j, 2*m < latticeDist x y}

private theorem neighbor_layer (i : Fin 6) : latticeDist 0 (neighbor i) = 1 := by
  fin_cases i <;> rfl

theorem clear_separates {R r m n : ℕ} (big : 4 ≤ r) (inner : 6*r ≤ R) (outer : R ≤ 10*r)
    (mp : 0 < m) (np : 1 ≤ n) (wide : 3*m+1 ≤ r) (size : 2*R ≤ 160*n*m) :
    clear r (3*m+1) (cutGrid R m n) ⊆ separated R m := by
  rintro ω ⟨⟨A⟩,free⟩
  choose t far road using A.reaches
  choose p simple covered using fun i => exists_simple_walk (road i)
  have last (i : Fin 4) : 20*r ≤ latticeDist 0 (t i) := by
    have low : 40*(r:ℝ) ≤ euclideanRadius (t i) := far i
    exact_mod_cast (show 20*(r:ℝ) ≤ (latticeDist 0 (t i):ℝ) by
      linarith only [low,euclideanRadius_le_two_latticeDist_zero (t i)])
  let U := fun i => {z | z ∈ (p i).support} ∩ boxAround 0 R
  have cut (i : Fin 4) : ∃ z, latticeDist 0 z = R ∧ Walk (U i) (neighbor (A.direction i)) z := by
    have chain : Walk {z | z ∈ (p i).support} (neighbor (A.direction i)) (t i) := by
      have h := walk_interval (p i) (Nat.zero_le (p i).length) le_rfl
      rw [(p i).getVert_zero,(p i).getVert_length] at h
      exact h.mono (by rintro _ ⟨k,_,rfl⟩; exact (p i).getVert_mem_support k)
    apply walk_first_hit_radius_prefix chain
    · change latticeDist 0 (neighbor _) ≤ R
      rw [neighbor_layer]; omega
    · change ¬latticeDist 0 (t i) ≤ R
      have := last i
      omega
  have sub (i : Fin 4) : U i ⊆ A.region i := fun z hz => covered i z hz.1
  let G : Threads ω {z | latticeDist 0 z = R} :=
    { A with
      region := U
      disjoint := fun {i j} h => (A.disjoint h).mono (sub i) (sub j)
      colored := fun i z hz => A.colored i z (sub i hz)
      reaches := cut }
  refine ⟨G,fun _ => inter_subset_right,?_⟩
  change ∀ i j, parityColor A.first i ≠ parityColor A.first j →
    ∀ x ∈ U i, R ≤ latticeDist 0 x + m → ∀ y ∈ U j, 2*m < latticeDist x y
  intro i j diff x hx edge y hy
  by_contra! close
  have hit : latticeDist 0 x ≤ R := hx.2
  obtain ⟨z,hz,zx⟩ := cutGrid_cover size mp np edge (by omega : latticeDist 0 x ≤ R+m)
  have zy := latticeDist_triangle z x y
  have start (k : Fin 4) : neighbor (A.direction k) ∉ boxAround z r := by
    have a := cutGrid_far hz
    have b := latticeDist_triangle 0 (neighbor (A.direction k)) z
    rw [neighbor_layer,latticeDist_comm (neighbor (A.direction k)) z] at b
    change ¬latticeDist z (neighbor _) ≤ r
    omega
  have stop (k : Fin 4) : t k ∉ boxAround z r := by
    have a := latticeDist_triangle 0 x z
    rw [latticeDist_comm x z] at a
    have b := latticeDist_triangle 0 z (t k)
    have c := last k
    change ¬latticeDist z (t k) ≤ r
    omega
  have twice (k : Fin 4) (q : Site) (hq : q ∈ U k) (near : latticeDist z q ≤ 3*m) :
      Nonempty (ColorArmBundle (Fin 2)
        (fun _ => {v | ω v = parityColor A.first k} ∩ (boxAround z (3*m+1-1))ᶜ)
        z (3*m+1) r) :=
    two_arms_of_transit (by omega) wide (p k) (simple k)
      (fun v hv => (A.colored k v (covered k v hv)).2) (start k) (stop k)
      ⟨q,hq.1,by simpa only [Nat.add_sub_cancel] using! near⟩
  obtain ⟨I⟩ := twice i x hx (by omega)
  obtain ⟨J⟩ := twice j y hy (by omega)
  apply free
  refine mem_iUnion₂.mpr ⟨z,hz,?_⟩
  cases h : parityColor A.first i
  · have eq : parityColor A.first j = true := by
      cases h' : parityColor A.first j
      · exact (diff (h.trans h'.symm)).elim
      rfl
    rw [h] at I
    rw [eq] at J
    exact ⟨annularJoin (w:=ω) J I⟩
  have eq : parityColor A.first j = false := by
    cases h' : parityColor A.first j
    · rfl
    exact (diff (h.trans h'.symm)).elim
  rw [h] at I
  rw [eq] at J
  exact ⟨annularJoin (w:=ω) I J⟩

/-- Only the single-hex sharp constant and the unmarked critical
disk estimates enter. The separation is a fixed fraction of radius. -/
theorem critical_separated {D : ℝ → Set Site} {B d : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (dp : 0 < d) (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ C : ℕ, 0 < C ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ R : ℕ in atTop,
      a ≤ (siteLaw critical).real (separated R (R/C)) * (R:ℝ)^(5/4:ℝ) := by
  obtain ⟨n,np,a,ap,ready⟩ := critical_clear disks papers dp sharp 644
  obtain ⟨T,fromT⟩ := eventually_atTop.mp ready
  refine ⟨8*(4*n),by omega,a,ap,?_⟩
  filter_upwards [eventually_ge_atTop (8*T+64*n)] with R big
  let r := R/8
  let m := r/(4*n)
  have rp : 4 ≤ r := by dsimp [r]; omega
  have inner : 6*r ≤ R := by dsimp [r]; omega
  have outer : R ≤ 10*r := by dsimp [r]; omega
  have dn : 0 < 4*n := by omega
  have mp : 0 < m := Nat.div_pos (by dsimp [r]; omega) dn
  have bound : 4*(n*m) ≤ r := by rw [← mul_assoc]; exact Nat.mul_div_le r (4*n)
  have nle := Nat.le_mul_of_pos_right n mp
  have mle := Nat.le_mul_of_pos_left m np
  have mul : (3*m+1)*n ≤ r := by
    rw [add_mul,one_mul,mul_assoc,mul_comm m n]
    omega
  have size : 2*R ≤ 160*n*m := by
    have up : r < 4*n*(m+1) := by
      rw [mul_add,mul_one]
      have := Nat.mod_add_div r (4*n)
      have := Nat.mod_lt r dn
      dsimp [m]; omega
    rw [mul_add,mul_one,mul_assoc] at up
    rw [mul_assoc]
    omega
  have lower := fromT r (by dsimp [r]; omega) (3*m+1) (by omega) mul (cutGrid R m n)
    (cutGrid_card ..) (fun _ hx => inner.trans (cutGrid_far hx))
  rw [← Nat.div_div_eq_div_mul]
  exact lower.trans (mul_le_mul
    (measureReal_mono (clear_separates rp inner outer mp np (by omega) size))
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show r ≤ R by omega))
      (by norm_num)) (by positivity) measureReal_nonneg)

#print axioms clear_separates
#print axioms critical_separated
end KiwiLean.R404.Triangular.Nolin.Gates
