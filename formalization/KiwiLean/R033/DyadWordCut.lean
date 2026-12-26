import KiwiLean.R033.MaximalPath
import KiwiLean.R033.PrefixDyadSum
/-! All old signed prefix observations are controlled by the original
dyadic row maxima, deterministically, without an independence assertion
under the conditioned law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem run_le_of_every_prefix (v:ℕ→ℝ)(m:ℕ){C:ℝ}(p:0≤C)
    (bounds:∀j,j≤m→|pref v j|≤C):runAbs v m≤C:=by
  induction m with
  | zero=>exact p
  | succ m ih=>
    change max _ _≤_
    exact max_le (ih fun j hj=>bounds j (Nat.le_succ_of_le hj)) (bounds _ le_rfl)

theorem run_cut_subadd (v:ℕ→ℝ)(k l:ℕ):
    runAbs v (k+l)≤runAbs v k+runAbs (fun j=>v (k+j)) l:=by
  let w:=fun j=>v (k+j)
  apply run_le_of_every_prefix v (k+l) (add_nonneg (runAbs_nonneg ..) (runAbs_nonneg ..))
  intro j hj
  by_cases a:j≤k
  · exact (pref_le_runAbs v a).trans (le_add_of_nonneg_right (runAbs_nonneg ..))
  · have eq:pref v j=pref v k+pref w (j-k):=by
      change ∑i∈range j,v i=_
      conv_lhs=>rw [show j=k+(j-k) by omega]
      exact sum_range_add v _ _
    rw [eq]
    exact (abs_add_le ..).trans (add_le_add (pref_le_runAbs v le_rfl) (pref_le_runAbs w (by omega)))

theorem dyad_run_cost (v:ℕ→ℝ){s:ℝ}(hs:s^2=1)(k:ℕ):
    runAbs (fun j=>s^j*v j) (firstDyadSite k)≤
      ∑i∈range k,runAbs (fun j=>s^j*v (firstDyadSite i+j)) (2^i*2):=by
  induction k with
  | zero=>simp [firstDyadSite,runAbs]
  | succ k ih=>
    rw [firstDyad_next,sum_range_succ]
    have eq:(fun j:ℕ=>s^(firstDyadSite k+j)*v (firstDyadSite k+j))=
       (fun j:ℕ=>s^j*v (firstDyadSite k+j)):=by
      funext j;rw [first_dyad_pow hs k j]
    exact (run_cut_subadd (fun j=>s^j*v j) (firstDyadSite k) (2^k*2)).trans (by rw [eq];exact add_le_add_left ih _)

#print axioms dyad_run_cost
end KiwiLean.R033
