import KiwiLean.R404.Dec23ContinuousTentAverage
import Mathlib.Data.ENat.Basic
/-! Exact lattice evaluation of the continuous area kernel, including
the peak vertex, endpoints, and the zero assigned to infinite volume. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real
open scoped Topology BigOperators Classical

theorem interval_single_read (n w k:ℕ)(v:ℕ→ℝ):
    (∑i∈range w,if k=n+i+1 then v i else 0)=if n<k ∧ k≤n+w then v (k-n-1) else 0:=by
  by_cases H:n<k ∧ k≤n+w
  · rw [ite_eq_left H]
    let j:=k-n-1
    have mem:j∈range w:=mem_range.mpr (by dsimp only [j];omega)
    have atj:k=n+j+1:=by dsimp only [j];omega
    calc _ = (if k=n+j+1 then v j else 0):=sum_eq_single_of_mem j mem (fun i _ ne=>ite_eq_right (by omega))
         _ = _:=ite_eq_left atj
  · rw [ite_eq_right H]
    apply sum_eq_zero
    intro i hi
    have iw:=mem_range.mp hi
    exact ite_eq_right (by omega)

theorem volumeTent_exact_double_ramp (n k:ℕ){w:ℕ}(wp:0<w):
    volumeTent (((k:ℝ)-(n:ℝ))/(w:ℝ))=
      ∑i∈range w,((if k=n+i+1 then tentSlope w i else 0)+(if k=(n+w)+i+1 then 1-tentSlope w i else 0)):=by
  rw [sum_add_distrib,interval_single_read,interval_single_read]
  have wp':0<(w:ℝ):=Nat.cast_pos.mpr wp
  rcases le_or_gt k n with low|low
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
    apply volumeTent_zero (Or.inl _)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr low)) wp'.le
  by_cases A:k≤n+w
  · let i:=k-n-1
    have iw:i<w:=by dsimp only [i];omega
    have E:k=n+i+1:=by dsimp only [i];omega
    rw [ite_eq_left ⟨low,A⟩,ite_eq_right (by omega),add_zero]
    change volumeTent (((k:ℝ)-(n:ℝ))/(w:ℝ))=tentSlope w i
    calc _ = volumeTent ((((n+i+1:ℕ):ℝ)-(n:ℝ))/(w:ℝ)):=by rw [←E]
         _ = _ := (left_right_tent n iw).1
  by_cases B:k≤n+w+w
  · let i:=k-(n+w)-1
    have iw:i<w:=by dsimp only [i];omega
    have E:k=n+w+i+1:=by dsimp only [i];omega
    rw [ite_eq_right (by omega),ite_eq_left ⟨by omega,B⟩,zero_add]
    change volumeTent (((k:ℝ)-(n:ℝ))/(w:ℝ))=1-tentSlope w i
    calc _ = volumeTent ((((n+w+i+1:ℕ):ℝ)-(n:ℝ))/(w:ℝ)):=by rw [←E]
         _ = _ := (left_right_tent n iw).2
  rw [ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
  apply volumeTent_zero (Or.inr _)
  apply (le_div_iff₀ wp').mpr
  have E:((n+w+w:ℕ):ℝ)≤k:=Nat.cast_le.mpr (le_of_not_ge B)
  push_cast at E;linarith only [E]

theorem finite_value_read {v:ℕ∞}{k:ℕ}(positive:0<k):
    v.toNat=k ↔ v=(k:ℕ∞):=by
  by_cases top:v=⊤
  · subst v;simp [positive.ne']
  · constructor
    · intro h
      rw [←ENat.natCast_toNat top,h]
    · rintro rfl;exact ENat.toNat_natCast _

#print axioms volumeTent_exact_double_ramp
#print axioms finite_value_read
end KiwiLean.R404.Triangular.RecordCross
end
