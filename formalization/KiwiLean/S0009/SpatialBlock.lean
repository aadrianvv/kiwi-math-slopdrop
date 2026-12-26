import KiwiLean.S0009.SpatialChain

/-! A spatial maximum over a block of length N costs at most a
constant times (1+N·speed·x) times the one-point tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
def blockConstant := 512*33*exp 2

lemma blockConstant_pos : 0 < blockConstant := by unfold blockConstant;positivity

lemma block_scale {V : Tilt} (N : ℕ) {x : ℝ} (p : 0 < x) :
    ∃ t d : ℕ, d ≤ N ∧ N < t*(d+1) ∧ 512*(d*V.speed)*x ≤ 1 ∧
      (t : ℝ) ≤ 512*(1+N*V.speed*x) := by
  let t := ⌊512*N*V.speed*x⌋₊+1
  have E := V.speed_pos
  have T : 0 < t := Nat.succ_pos _
  have K : 512*N*V.speed*x < t := by
    unfold t
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨t,N/t,Nat.div_le_self _ _,Nat.lt_mul_div_succ N T,?_,?_⟩
  · have D : (↑(N/t:ℕ):ℝ)*t ≤ N := by exact_mod_cast Nat.div_mul_le_self N t
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < t by exact_mod_cast T)
    linarith [mul_le_mul_of_nonneg_right D (show 0 ≤ 512*V.speed*x by positivity)]
  unfold t
  rw [Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ 512*N*V.speed*x by positivity)]

namespace Reaches
variable {V : Tilt} {μ : Measure Word} [IsFiniteMeasure μ] {b : ℤ → ℝ}
    (R : V.Reaches μ b) (bn : ∀ z, 0 ≤ b z)
    {x B : ℝ} (p : 2 ≤ x) (bp : 0 ≤ B)
include R bn p bp

lemma short {a : ℤ} {N : ℕ} (bd : ∀ z ∈ segment a N, b z ≤ B)
    (l : 512*(N*V.speed)*x ≤ 1) :
    μ.real (V.Crest x a N) ≤ 33*B*exp (2-x) := by
  have E := R.miss bn (d := 1) (j := 0) (x := x)
    (by linarith) le_rfl bp bd (by simpa only [pow_zero,mul_one] using l)
  have G := R.marginal bn a (show 0 < x-1 by linarith)
  have H := G.trans (mul_le_mul_of_nonneg_right (bd a (by simp [segment])) (exp_pos _).le)
  simp only [threshold,pow_zero,div_one,Nat.cast_zero,mul_zero,sub_zero] at E
  have U : V.Crest x a N ⊆ {w | x-1 ≤ V.height w a} ∪ V.Miss x (x-1) a N :=
    fun w hw => (le_or_gt (x-1) (V.height w a)).imp_right fun h => ⟨hw,h⟩
  apply (measureReal_mono U).trans
  apply (measureReal_union_le _ _).trans
  rw [show 1-(x-1) = 2-x by ring] at H
  linarith [add_le_add H (E.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show 2-x-5*1 ≤ 2-x by linarith)) (by positivity)))]

lemma block {a : ℤ} {N : ℕ} (bd : ∀ z ∈ segment a N, b z ≤ B) :
    μ.real (V.Crest x a N) ≤ blockConstant*(1+N*V.speed*x)*B*exp (-x) := by
  obtain ⟨t,d,l,q,k,m⟩ := block_scale (V := V) N (show 0 < x by linarith)
  have H : μ.real (V.Crest x a N) ≤ t*(33*B*exp (2-x)) := by
    apply child_measure t (fun i => V.Crest x (child a N d i) d)
    · exact fun i _ => R.short bn p bp (fun z hz => bd z (child_inside a l i hz)) k
    rintro w ⟨z,hz,g⟩
    obtain ⟨i,hi,e⟩ := child_cover q hz
    exact ⟨i,hi,z,e,g⟩
  apply (H.trans (mul_le_mul_of_nonneg_right m (by positivity))).trans
  rw [sub_eq_add_neg,exp_add,blockConstant]
  exact le_of_eq (by ring)

end Reaches
end Tilt
end KiwiLean.S0009
