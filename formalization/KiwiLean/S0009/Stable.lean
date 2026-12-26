import KiwiLean.S0009.Horizon
import KiwiLean.S0009.Trough

/-! A high occupation count forces a whole nearby block to be
almost as high. Counts omit the terminal point, so they agree
exactly with the time spent by the step process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def gridCount (w : Path) (n : ℕ) (z : ℤ) :=
  ∑ i ∈ Finset.range n, if position w i = z then (1:ℕ) else 0

lemma count_visit (w : Path) (n : ℕ) (z : ℤ) :
    gridCount w n z ≤ visits w n z ∧ visits w n z ≤ gridCount w n z + 1 := by
  rw [visits,Finset.sum_range_succ,gridCount]
  split <;> omega

def Stable (n : ℕ) (R A δ : ℝ) (M : ℕ) (w : Path) :=
  ∀ z : ℤ, |(z:ℝ)| ≤ R*√n → ∀ k : ℕ, k ≤ M →
    (k+4:ℝ)*√n ≤ A*gridCount w n z →
    ∃ a : ℤ, z ∈ segment a ⌊δ*√n⌋₊ ∧
      ∀ y ∈ segment a ⌊δ*√n⌋₊, (k:ℝ)*√n ≤ A*gridCount w n y

namespace Tilt

variable (V : Tilt)

def Broken (M : ℕ) (a : ℤ) (N : ℕ) :=
  {w | ∃ k : ℕ, k ≤ M ∧ w ∈ V.Hole (k+1:ℝ) a N}

def Cracks (M : ℕ) (R D : ℕ) (t : ℕ) :=
  {w | ∃ i < t, w ∈ V.Broken M (child (-↑R) (2*R) D i) D}

lemma cracks_cost (n M R D t j : ℕ)
    (l : 512*16^j*(D*V.speed)*(M+3:ℝ) ≤ 1) :
    (V.horizon n).real (V.Cracks M R D t) ≤ t * (↑(M+1:ℕ) * (64*exp (-6*j))) := by
  apply child_measure t (fun i => V.Broken M (child (-↑R) (2*R) D i) D)
  · intro i _
    apply child_measure (M+1) (fun k => V.Hole (k+1:ℝ) (child (-↑R) (2*R) D i) D)
    · intro k hk
      apply (V.reach_horizon n).hole (by simp)
      have := V.speed_pos
      apply le_trans _ l
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [(Nat.cast_le.mpr (show k ≤ M by omega) : (k:ℝ) ≤ M)]
    rintro w ⟨k,b,e⟩
    exact ⟨k,by omega,e⟩
  exact fun _ h => h

lemma compare_count {n : ℕ} {A : ℝ} (e : V.speed*√n = A)
    {w : Path} {v : Word} (l : v ∈ duration n) (m : Matches v (shift w 0)) (z : ℤ) :
    |A*gridCount w n z - V.height v z*√n| ≤ √n := by
  have E : shift w 0 = w := funext fun _ => by simp [shift]
  rw [E] at m
  have F := m.count_eq z
  rw [show v.length = n from l] at F
  have G := count_visit w n z
  have C : (gridCount w n z:ℝ) ≤ localCount v z + 1 := by
    exact_mod_cast (show gridCount w n z ≤ localCount v z + 1 by split at F <;> omega)
  have D : (localCount v z:ℝ) ≤ gridCount w n z + 1 := by
    exact_mod_cast (show localCount v z ≤ gridCount w n z + 1 by omega)
  have H := V.speed_pos
  rw [←e,Tilt.height,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right C (show 0 ≤ V.speed*√n by positivity),
    mul_le_mul_of_nonneg_right D (show 0 ≤ V.speed*√n by positivity),
    mul_le_mul_of_nonneg_right V.speed_lt.le (sqrt_nonneg (n:ℝ))]

lemma stable_off_cracks {n : ℕ} (p : 0 < n) {R A δ : ℝ} (e : V.speed*√n = A)
    {M t : ℕ} (b : 2*⌈R*√n⌉₊ < t*(⌊δ*√n⌋₊+1))
    {w : Path} {v : Word} (l : v ∈ duration n) (m : Matches v (shift w 0))
    (h : v ∉ V.Cracks M ⌈R*√n⌉₊ ⌊δ*√n⌋₊ t) : Stable n R A δ M w := by
  intro z hz k hk q
  let r := ⌈R*√n⌉₊
  let d := ⌊δ*√n⌋₊
  have S : 0 < √n := by positivity
  have T : |z| ≤ (r:ℤ) := by
    have H := hz.trans (Nat.le_ceil _)
    rw [←Int.cast_abs] at H
    exact_mod_cast H
  have P : z ∈ segment (-↑r) (2*r) := by
    rw [abs_le] at T
    simp only [segment,mem_Icc]
    omega
  obtain ⟨i,hi,g⟩ := child_cover b P
  let a := child (-↑r) (2*r) d i
  have Z : (k+1:ℝ)+2 ≤ V.height v z := by
    apply le_of_mul_le_mul_right _ S
    linarith [(abs_le.mp (V.compare_count e l m z)).2]
  refine ⟨a,g,?_⟩
  intro y hy
  have Y : (k+1:ℝ) ≤ V.height v y := le_of_not_gt fun q =>
    h ⟨i,hi,k,hk,⟨z,g,Z⟩,y,hy,q⟩
  linarith [mul_le_mul_of_nonneg_right Y S.le,(abs_le.mp (V.compare_count e l m y)).1]

end Tilt
end KiwiLean.S0009
