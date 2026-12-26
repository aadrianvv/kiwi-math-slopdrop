import KiwiLean.S0009.Swing
import KiwiLean.S0009.RealFilter

/-! Deterministic interpolation from an equispaced grid of positions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def cell (n i : ℕ) := Ico ((i:ℝ)/n) ((i+1:ℝ)/n)

def Tracked (w : Path) (n : ℕ) (f : ℝ → ℝ) (ε : ℝ) :=
  ∀ i < n, ∀ t ∈ cell n i, |(position w i:ℝ)/√n-f t| ≤ ε

lemma cell_coarse {K m i : ℕ} (kp : 0 < K) (mp : 0 < m) (l : i < K*m)
    {t : ℝ} (h : t ∈ cell (K*m) i) :
    t ∈ Icc (0:ℝ) 1 ∧ ((i/m:ℕ):ℝ)/K ∈ Icc (0:ℝ) 1 ∧
    |((i/m:ℕ):ℝ)/K - t| ≤ 1/K := by
  have P : 0 < (K:ℝ) := by positivity
  have M : 0 < (m:ℝ) := by positivity
  have F : (i:ℝ)/((K:ℝ)*m) ≤ t := by simpa only [Nat.cast_mul] using h.1
  have G : t < (i+1:ℝ)/((K:ℝ)*m) := by simpa only [Nat.cast_mul] using h.2
  have A : ((i/m:ℕ):ℝ)*m ≤ i := by exact_mod_cast Nat.div_mul_le_self i m
  have B : (i:ℝ)+1 ≤ (((i/m:ℕ):ℝ)+1)*m := by
    exact_mod_cast (show i+1 ≤ (i/m+1)*m from Nat.succ_le_of_lt (by
      rw [←Nat.div_lt_iff_lt_mul mp];omega))
  have C : ((i/m:ℕ):ℝ)/K ≤ t := by
    apply le_trans _ F
    rw [div_le_div_iff₀ P (by positivity)]
    linarith [mul_le_mul_of_nonneg_right A P.le]
  have D : t ≤ 1 := by
    apply G.le.trans
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast l)
  have Z : 0 ≤ ((i/m:ℕ):ℝ)/K := by positivity
  refine ⟨⟨Z.trans C,D⟩,⟨Z,C.trans D⟩,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr C)]
  have U : t ≤ (((i/m:ℕ):ℝ)+1)/K := by
    apply G.le.trans
    rw [div_le_div_iff₀ (by positivity) P]
    linarith [mul_le_mul_of_nonneg_right B P.le]
  rw [add_div] at U
  linarith

lemma tracked_grid {K m : ℕ} (kp : 0 < K) (mp : 0 < m) {ε : ℝ}
    {f : ℝ → ℝ} {w : Path} (c : UniformStep f ε K) (g : w ∉ poorGrid K m ε)
    (h : ∀ i : Fin K, |(position w (i.val*m):ℝ)/√(↑(K*m:ℕ):ℝ) - f (i.val/(K:ℝ))| < ε) :
    Tracked w (K*m) f (3*ε) := by
  intro i hi t ht
  let j := i/m
  let r := i%m
  have E : j*m+r = i := by rw [mul_comm];exact Nat.div_add_mod _ _
  have J : j < K := (Nat.div_lt_iff_lt_mul mp).mpr hi
  have Q : |(position (shift w (j*m)) r:ℝ)| < ε*√K*√m := by
    by_contra! p
    exact g (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr J,r,(Nat.mod_lt i mp).le,p⟩)
  have A : |(position w i:ℝ)/√(↑(K*m:ℕ):ℝ) - (position w (j*m):ℝ)/√(↑(K*m:ℕ):ℝ)| ≤ ε := by
    rw [←sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (by positivity),
      ←E,position_add,Int.cast_add,add_sub_cancel_left,Nat.cast_mul,sqrt_mul (by positivity)]
    linarith
  obtain ⟨T,F,G⟩ := cell_coarse kp mp hi ht
  have B : |(position w (j*m):ℝ)/√(↑(K*m:ℕ):ℝ) - f (j/(K:ℝ))| < ε := h ⟨j,J⟩
  have C : |f (j/(K:ℝ))-f t| ≤ ε := c _ F t T G
  rw [abs_le] at A C ⊢
  rw [abs_lt] at B
  constructor <;> linarith

end KiwiLean.S0009
