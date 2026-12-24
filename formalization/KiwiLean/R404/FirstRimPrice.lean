import KiwiLean.R404.FirstRim
import KiwiLean.R404.SwitchAnnuli

/-! A mixed four-arm shell may be replaced by an alternating
extension on the exterior bits at a bounded price. Configurations
lost on the first cut have arbitrarily small *relative* cost against
the shorter shell. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Switch Nolin.Gates
open scoped Classical

variable {s R T m r n : ℕ}

theorem band_outer {s : ℕ} (size : 2*R ≤ s) :
    Disjoint (band R) (boxAround 0 T ∩ (boxAround 0 (s-1))ᶜ) := by
  refine disjoint_left.mpr fun x hx hy => hy.2 ?_
  have := hx.2
  change latticeDist 0 x ≤ s-1
  omega

theorem band_inner {t : ℕ} (size : 2*t ≤ R) :
    Disjoint (band R) (boxAround 0 t ∩ (boxAround 0 (s-1))ᶜ) := by
  apply disjoint_left.mpr
  intro x hx hy
  have sm : latticeDist 0 x ≤ t := hy.1
  have := hx.1
  omega

theorem relative_unsafe {s t : ℕ} {ε : ℝ} (M : Mesh R m r n)
    (bound : (siteLaw critical).real (unsafeCut R m r n) ≤ ε)
    (off : Disjoint (band R) (boxAround 0 t ∩ (boxAround 0 (s-1))ᶜ)) :
    (siteLaw critical).real (unsafeCut R m r n ∩ phaseEvent 2 0 s t) ≤
      ε * phaseCost critical 2 0 s t := by
  rw [measureReal_inter_of_reads critical (band_finite _) ((finite_boxAround ..).subset inter_subset_left)
    off (unsafe_reads M) (shell_reads 2 0 s t)]
  exact mul_le_mul_of_nonneg_right bound measureReal_nonneg

private theorem color_cost {h D : ℕ} (M : Mesh R m r n) (start : 2*s ≤ R) (finish : 2*R ≤ T)
    (tiny : 100*h ≤ m) (hp : 1 ≤ h) (dp : 1 ≤ D) (size : 2*R ≤ 160*D*h) :
    (siteLaw critical).real (phaseEvent 2 0 s T \ unsafeCut R m r n) ≤
      ((644*D:ℕ):ℝ)^4 * (3*(siteLaw critical).real (possibleExterior R T)) := by
  let I := Fin 4 → ↥(cutGrid R h D)
  let E := fun f : I => landed R T h (fun i => (f i).val)
  have rp : 1 ≤ R := by have := M.mr; have := M.rr; omega
  have cover : phaseEvent 2 0 s T \ unsafeCut R m r n ⊆ ⋃ j : I, E j :=
    fun _ h => mem_iUnion.mpr (first_land M start finish tiny hp dp size h.2 h.1)
  have card : Fintype.card I ≤ (644*D)^4 := by
    simp only [I,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left (cutGrid_card ..) _
  have each (f : I) : (siteLaw critical).real (E f) ≤
      3 * (siteLaw critical).real (possibleExterior R T) := by
    rcases (E f).eq_empty_or_nonempty with none|yes
    · rw [none,measureReal_empty]; positivity
    obtain ⟨ν,sub⟩ := fixed_wires hp yes
    exact (measureReal_mono sub).trans (fill_stars_price (by omega) rp ν)
  apply ((measureReal_mono cover).trans (measureReal_iUnion_fintype_le E)).trans
  apply (Finset.sum_le_sum (fun f _ => each f)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)

theorem switch_price {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ T : ℕ, 8*s ≤ T →
      phaseCost critical 2 0 s T ≤
      C*(siteLaw critical).real (possibleExterior (4*s) T) + ε*phaseCost critical 2 0 (8*s) T := by
  obtain ⟨n,np,good⟩ := unsafe_price pos
  let D := 100*n
  have dp : 1 ≤ D := by unfold D; omega
  obtain ⟨N,fromN⟩ := eventually_atTop.mp good
  refine ⟨((644*D:ℕ):ℝ)^4*3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+D)] with s big T finish
  let R := 4*s
  let h := R/D
  have hp : 1 ≤ h := Nat.div_pos (by dsimp [R]; omega) dp
  obtain ⟨r,M,bound⟩ := fromN R (by dsimp [R]; omega)
  have tiny : 100*h ≤ R/n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
    rw [show 100*h*n = D*h by unfold D; ring]
    exact Nat.mul_div_le R D
  have size : 2*R ≤ 160*D*h := by
    have low : R < (h+1)*D := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self h)
    have more := Nat.le_mul_of_pos_right D hp
    rw [add_mul,one_mul,mul_comm h D] at low
    rw [mul_assoc]; omega
  have yes := color_cost (s:=s) (T:=T) M (by dsimp [R]; omega) (by dsimp [R]; omega)
    tiny hp dp size
  have no := relative_unsafe (s:=8*s) (t:=T) M bound (band_outer (by dsimp [R]; omega))
  have sub : phaseEvent 2 0 s T ⊆ (phaseEvent 2 0 s T \ unsafeCut R (R/n) r n) ∪
      (unsafeCut R (R/n) r n ∩ phaseEvent 2 0 (8*s) T) := by
    intro ω hit
    by_cases bad : ω ∈ unsafeCut R (R/n) r n
    · exact .inr ⟨bad,shrink_inner (by omega) finish hit⟩
    exact .inl ⟨hit,bad⟩
  rw [mul_assoc]
  exact ((measureReal_mono sub).trans (measureReal_union_le ..)).trans (add_le_add yes no)

#print axioms switch_price
end KiwiLean.R404.Triangular.Shore
