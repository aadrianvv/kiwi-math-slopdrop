import KiwiLean.R404.TileBoundaryOpen

/-! Distinct disk boundary points admit a separating diameter
whose two ends avoid a prescribed boundary fiber. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

open Complex
open scoped ComplexConjugate
variable {u v a z x : ℂ} {g : ℂ → ℂ}

def side (a z : ℂ) : ℝ := (z*conj a).im

theorem endpoints (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (zero : side a z = 0) : z = a ∨ z = -a := by
  have n : ‖z*conj a‖ = 1 := by rw [norm_mul,norm_conj,ha,hz,one_mul]
  have e : |(z*conj a).re| = 1 := (abs_re_eq_norm.mpr zero).trans n
  have c : a*conj a = 1 := by rw [mul_conj,normSq_eq_norm_sq,ha,one_pow,ofReal_one]
  have nz : conj a ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_conj,ha];exact one_ne_zero)
  rcases (abs_eq zero_le_one).mp e with h|h
  · left
    apply mul_right_cancel₀ nz
    rw [c]
    exact Complex.ext h zero
  right
  apply mul_right_cancel₀ nz
  rw [neg_mul,c]
  exact Complex.ext (by rw [neg_re,one_re];exact h) (by rw [neg_im,one_im,neg_zero];exact zero)

theorem signs (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ne : u ≠ v) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ side a u < 0 ∧ 0 < side a v := by
  let d := ‖u-v‖
  have dp : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have old := normSq_pos.mpr (sub_ne_zero.mpr ne)
  rw [normSq_sub,normSq_eq_norm_sq,normSq_eq_norm_sq,hu,hv,one_pow] at old
  have rev := normSq_pos.mpr (sub_ne_zero.mpr ne.symm)
  rw [normSq_sub,normSq_eq_norm_sq,normSq_eq_norm_sq,hv,hu,one_pow] at rev
  let a := (u-v)*I/(d:ℂ)
  have form (w : ℂ) : side a w = -((w*conj u).re - (w*conj v).re)/d := by
    unfold side a
    rw [map_div₀,map_mul,map_sub,conj_I,conj_ofReal,← mul_div_assoc,← mul_assoc,mul_sub,
      mul_neg,div_ofReal_im,neg_im,mul_I_im,sub_re]
  refine ⟨a,?_,?_,?_⟩
  · unfold a
    rw [norm_div,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos dp]
    exact div_self dp.ne'
  · rw [form,mul_conj,ofReal_re,normSq_eq_norm_sq,hu]
    exact div_neg_of_neg_of_pos (by linarith) dp
  rw [form,mul_conj,ofReal_re,normSq_eq_norm_sq,hv]
  exact div_pos (by linarith) dp

theorem separator (h : DiffContOnCl ℂ g (ball 0 1)) (nz : g 0 ≠ x)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ne : u ≠ v) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ side a u < 0 ∧ 0 < side a v ∧ g a ≠ x ∧ g (-a) ≠ x := by
  obtain ⟨a,unit,low,high⟩ := signs hu hv ne
  let A := {w | side w u < 0 ∧ 0 < side w v}
  have op : IsOpen A := (isOpen_lt (show Continuous (fun w => side w u) by
    unfold side;fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (show Continuous (fun w => side w v) by unfold side;fun_prop))
  let f := fun z => (g z - x)*(g (-z) - x)
  have b : DiffContOnCl ℂ (fun z => g (-z)) (ball 0 1) := by
    simpa using rotation h (show ‖(-1:ℂ)‖ = 1 by simp)
  have d : DiffContOnCl ℂ f (ball 0 1) :=
    ⟨(h.sub_const x).1.mul (b.sub_const x).1,(h.sub_const x).2.mul (b.sub_const x).2⟩
  have t : f 0 ≠ 0 := by simpa [f] using mul_ne_zero (sub_ne_zero.mpr nz) (sub_ne_zero.mpr nz)
  obtain ⟨w,⟨l,r⟩,s,m⟩ := boundary_open d t op unit ⟨low,high⟩
  exact ⟨w,s,l,r,fun e => m (by simp [f,e]),fun e => m (by simp [f,e])⟩

#print axioms separator

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
