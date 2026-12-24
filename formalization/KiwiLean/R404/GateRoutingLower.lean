import KiwiLean.R404.GateRoutingPrice
import KiwiLean.R404.GateCriticalTransfer

/-! The critical lower bound from unmarked critical arm estimates
and a deterministic routing problem. The mesh selection costs at
most a fixed number of labelled patch tuples, independent of scale. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm ArmMenger
open scoped Classical

private theorem seed_cover {R m D : ℕ} (dp : 1 ≤ D) (big : D ≤ R) (rp : 2 ≤ R) :
    spaced R m ⊆ ⋃ j : Bool × (Fin 4 → ↥(cutGrid R (R/D) D)),
      seed R m (R/D) j.1 (fun i => (j.2 i).val) := by
  rintro ω ⟨A,inside,apart⟩
  let h := R/D
  have hp : 0 < h := Nat.div_pos big dp
  have size : 2*R ≤ 160*D*h := by
    have := Nat.mod_add_div R D
    have left := Nat.mod_lt R dp
    have right := Nat.le_mul_of_pos_right D hp
    rw [mul_assoc]
    dsimp [h] at *
    omega
  have touch (i : Fin 4) : ∃ z, latticeDist 0 z = R ∧
      Walk (A.region i ∩ insert z (boxAround 0 (R-1))) (neighbor (A.direction i)) z := by
    obtain ⟨x,edge,w⟩ := A.reaches i
    have low (j : Fin 6) : latticeDist 0 (neighbor j) = 1 := by fin_cases j <;> rfl
    have near : neighbor (A.direction i) ∈ boxAround 0 (R-1) := (low _).le.trans (by omega)
    rcases w.stay_or_first_exit near with through | ⟨y,z,pre,step,hz,nz⟩
    · have h : latticeDist 0 x ≤ R-1 := through.target_mem.2
      have e : latticeDist 0 x = R := edge
      omega
    have a : latticeDist 0 z ≤ R := inside i hz
    have f : ¬latticeDist 0 z ≤ R-1 := nz
    refine ⟨z,by omega,?_⟩
    exact (pre.mono (V:=A.region i ∩ insert z (boxAround 0 (R-1)))
      (fun _ q => ⟨q.1,Or.inr q.2⟩)).tail step ⟨hz,Or.inl rfl⟩
  choose z edge path using touch
  have marked (i : Fin 4) : ∃ q ∈ cutGrid R h D, z i ∈ boxAround q h := by
    have eq : latticeDist 0 (z i) = R := edge i
    exact cutGrid_cover size hp dp (by omega : R ≤ latticeDist 0 (z i) + h) (by omega)
  choose q mesh close using marked
  refine mem_iUnion.mpr ⟨⟨A.first,fun i => ⟨q i,mesh i⟩⟩,?_⟩
  exact ⟨⟨A,rfl,inside,apart,fun i => ⟨z i,close i,edge i,path i⟩⟩⟩

theorem selection (p : Icc (0:ℝ) 1) {R W m D N : ℕ} (dp : 1 ≤ D) (big : 3*D ≤ R)
    (low : 4*R ≤ W) (high : W ≤ 4*R+3) {k : ℝ} (kp : 0 < k)
    (cost : ∀ {b : Bool} {u : Fin 4 → Site}, Routing W R m (R/D) N b u →
        (siteLaw p).real (seed R m (R/D) b u) * k ≤ mass p W)
    (path : ∀ (b : Bool) (u : Fin 4 → Site), (∀ i, u i ∈ cutGrid R (R/D) D) →
      (seed R m (R/D) b u).Nonempty →
      ∀ V : ℕ, 4*R ≤ V → V ≤ 4*R+3 → Nonempty (Routing V R m (R/D) N b u)) :
    (siteLaw p).real (spaced R m) * k ≤ (2 * (644*(D:ℝ))^4) * mass p W := by
  let I := Bool × (Fin 4 → ↥(cutGrid R (R/D) D))
  let E := fun j : I => seed R m (R/D) j.1 (fun i => (j.2 i).val)
  have pay (j : I) : (siteLaw p).real (E j) * k ≤ mass p W := by
    rcases (E j).eq_empty_or_nonempty with nil|yes
    · rw [nil,measureReal_empty,zero_mul]; exact measureReal_nonneg
    obtain ⟨P⟩ := path j.1 (fun i => (j.2 i).val) (fun i => (j.2 i).property) yes W low high
    exact cost P
  have card : Fintype.card I ≤ 2*(644*D)^4 := by
    simp only [I,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cutGrid_card ..) _)
  have row : (siteLaw p).real (spaced R m) ≤ ∑ j : I, (siteLaw p).real (E j) :=
    (measureReal_mono (seed_cover dp (by omega : D ≤ R) (by omega))).trans (measureReal_iUnion_fintype_le E)
  apply (mul_le_mul_of_nonneg_right row kp.le).trans
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (fun j _ => pay j)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) measureReal_nonneg

theorem critical_lower_of_spacing
    (spacing : ∃ C : ℕ, 32 ≤ C ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ R : ℕ in atTop,
      a ≤ (siteLaw critical).real (spaced R (R/C)) * (R:ℝ)^(5/4:ℝ))
    (paths : routingProblem) : CriticalLower := by
  obtain ⟨C,Cp,a,ap,law⟩ := spacing
  obtain ⟨M,N,cm,route⟩ := paths C Cp
  obtain ⟨k,kp,cost⟩ := uniform_route_price N
  obtain ⟨T,fromT⟩ := eventually_atTop.mp (law.and route)
  have mp : 0 < M := by omega
  let f := 2 * (644*(M:ℝ))^4
  have fp : 0 < f := by unfold f; positivity
  refine ⟨a*k/f,div_pos (mul_pos ap kp) fp,?_⟩
  filter_upwards [eventually_ge_atTop (4*T+12*M)] with W size
  let R := W/4
  have big : 3*M ≤ R := by dsimp [R]; omega
  have wp : 1 ≤ W := by omega
  have hw : R ≤ W := by dsimp [R]; omega
  have hp : 3 ≤ R/M := (Nat.le_div_iff_mul_le mp).mpr big
  obtain ⟨low,plan⟩ := fromT R (by dsimp [R]; omega)
  have pay := selection critical mp big (by dsimp [R]; omega : 4*R ≤ W) (by dsimp [R]; omega)
    kp (fun P => cost wp hw hp P) plan
  rw [div_le_iff₀ fp]
  calc
    _ ≤ (siteLaw critical).real (spaced R (R/C)) * (R:ℝ)^(5/4:ℝ) * k :=
      mul_le_mul_of_nonneg_right low kp.le
    _ = (siteLaw critical).real (spaced R (R/C)) * k * (R:ℝ)^(5/4:ℝ) := mul_right_comm ..
    _ ≤ f * mass critical W * (W:ℝ)^(5/4:ℝ) :=
      mul_le_mul pay (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hw)
        (by norm_num)) (by positivity) (mul_nonneg fp.le measureReal_nonneg)
    _ = _ := by ring

theorem critical_lower_of_routing {d : ℝ}
    (prices : CriticalPrices)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (paths : routingProblem) : CriticalLower :=
  critical_lower_of_spacing (critical_spaced prices dp sharp) paths

#print axioms critical_lower_of_routing
end KiwiLean.R404.Triangular.Nolin.Gates
