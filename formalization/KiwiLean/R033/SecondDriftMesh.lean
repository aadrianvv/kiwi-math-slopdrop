import KiwiLean.R033.SecondRawWall

/-! The alternating deterministic error is bounded by the very
first summand of the polynomial error envelope. All dyadic
configurations therefore use the same summable power wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def secondBase (n : ℕ) (μ p D : ℝ) (i : Fin 4) (t : ℝ) :=
  secondDriftCharge n μ (readNeg i) t + escapeCoat (terminalCut n) p D t

theorem secondBase_cont (n : ℕ) (μ p D : ℝ) (i : Fin 4) :
    Continuous (secondBase n μ p D i) :=
  (continuous_const.mul (blockProfile_continuous _)).add (powerCoat_cont ..)

theorem secondBase_nonneg {μ D : ℝ} (mp : 0 ≤ μ) (dp : 0 ≤ D)
    (n : ℕ) (p : ℝ) (i : Fin 4) (t : ℝ) :
    0 ≤ secondBase n μ p D i t :=
  add_nonneg (secondDriftCharge_nonneg mp ..) (escapeCoat_nonneg _ _ dp _)

def secondPowerEvent (F : FBM (1/2)) (h : ℕ) (p D : ℝ) :=
  let A := physicalSecondSign F h (escapeWindow h) (escapeCoat h p D)
  endsEvent A A

def secondCost (μ : ℝ) := sqrt 2 * μ * 2 + 1

theorem secondCost_pos {μ : ℝ} (mp : 0 ≤ μ) : 0 < secondCost μ := by
  unfold secondCost; positivity

theorem second_drift_mesh {h : ℕ} (wh : 2 ≤ h) (p : ℝ) (i : Fin 4) (t : ℝ) :
    blockProfile (log 2) t ≤
      sharpAdded univ (fun j => 3*escapeLevel h p j) (tagCenter h) i t := by
  let N := prefixCover h
  let v := transferLevel p N
  have large : h ≤ firstDyadSite N := prefixCover_large h
  have np : 0 < N := by
    by_contra! e
    rw [show N = 0 by omega] at large
    simp [firstDyadSite] at large
    omega
  have vp (j) : 0 < v j := transferLevel_pos ..
  have one : 1 ≤ v 0 := by
    simp only [v,transferLevel,Nat.cast_zero,zero_add,one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  have init : blockProfile (log 2) t ≤
      ∑ j ∈ range N, v j * blockProfile (log (actualStart j)) t := by
    have low := Finset.single_le_sum (f:=fun j => v j * blockProfile (log (actualStart j)) t)
      (fun j _ => mul_nonneg (vp j).le (blockProfile_positive ..).le) (mem_range.mpr np)
    simp only [actualStart,pow_zero,mul_one] at low
    exact (le_mul_of_one_le_left (blockProfile_positive ..).le one).trans low
  have pos : 0 ≤ (∑ j ∈ range N, v j) := sum_nonneg fun j _ => (vp j).le
  have extra := mul_nonneg (add_nonneg zero_le_one pos)
    (blockProfile_positive (log ((h:ℝ)+2)) t).le
  rw [escape_mesh_sum]
  linarith only [init,extra,(blockProfile_positive (log 2) t).le]

theorem secondBase_subset (F : FBM.{0} (1/2)) {μ : ℝ} (mp : 0 ≤ μ)
    {n : ℕ} (wh : 2 ≤ terminalCut n) {p D : ℝ}
    (mesh : ∀ i : Fin 4, ∀ t ∈ escapeWindow (terminalCut n),
      sharpAdded univ (fun j => 3*escapeLevel (terminalCut n) p j) (tagCenter (terminalCut n)) i t ≤
      escapeCoat (terminalCut n) p D t) :
    escapeWall F (terminalCut n) (secondBase n μ p D) ⊆
      secondPowerEvent F (terminalCut n) p (secondCost μ*D) := by
  let h := terminalCut n
  let k := secondBase n μ p D
  have le (i : Fin 4) (neg : readNeg i = true) (t : ℝ) (ht : t ∈ escapeWindow h) :
      k i t ≤ escapeCoat h p (secondCost μ*D) t := by
    have bd := (second_drift_mesh wh p i t).trans (mesh i t ht)
    unfold k secondBase secondDriftCharge
    rw [neg,show secondDriftScale n true = 1 by rfl,mul_one]
    apply (add_le_add (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ sqrt 2*μ*2)) le_rfl).trans_eq
    unfold h escapeCoat powerCoat secondCost
    ring
  rw [escapeWall_split]
  intro z hz
  exact ⟨fun t ht => (hz.1.2 t ht).trans (le 1 rfl t ht),
    fun t ht => (hz.2.1.2 t ht).trans (le 3 rfl t ht)⟩

#print axioms second_drift_mesh
#print axioms secondBase_subset
end KiwiLean.R033
