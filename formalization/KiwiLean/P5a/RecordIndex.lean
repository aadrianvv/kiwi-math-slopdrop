import KiwiLean.P5a.RecordThreat
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-! Fair chronological words as reversed finite sign functions. -/
namespace KiwiLean.P5a.Replay
open Finset Crossing.Dual
noncomputable section

theorem av_fin (N : ℕ) (f : Word → ℝ) :
    av N f = (∑ w : Fin N → Bool, f (List.ofFn w)) * (1/2:ℝ)^N := by
  induction N generalizing f with
  | zero => simp [av]
  | succ N ih =>
    rw [av_succ,ih,ih,← (Fin.consEquiv (fun _ : Fin (N+1) ↦ Bool)).sum_comp
      (fun w ↦ f (List.ofFn w)),Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
    change _ = ((∑ w : Fin N → Bool, f (List.ofFn (Fin.cons true w))) +
      ∑ w : Fin N → Bool, f (List.ofFn (Fin.cons false w))) * ((1/2:ℝ)^N * (1/2))
    simp only [List.ofFn_cons]
    ring

theorem av_chrono (N : ℕ) (f : Word → ℝ) :
    av N f = ∑ w : Fin N → Bool, f (chrono w) * (1/2:ℝ)^N := by
  rw [← av_reverse N f,av_fin,← sum_mul]
  rfl

variable {N i : ℕ}

theorem chrono_get (w : Fin N → Bool) (hi : i < N) :
    (chrono w)[i]? = some (expand w (N-1-i)) := by
  unfold chrono
  have hl : i < (List.ofFn w).reverse.length := by simpa using hi
  rw [List.getElem?_eq_getElem hl,List.getElem_reverse,List.getElem_ofFn,
    expand,dite_eq_left (show N-1-i < N by omega)]
  congr 2
  exact Fin.ext (by simp)

theorem chrono_site (w : Fin N → Bool) (hi : i < N) (R : ℝ) :
    site R N (expand w) (N-1-i+1) = R * (height true ((chrono w).take i) : ℝ) := by
  rw [site_back w R (show N-1-i+1 ≤ N by omega),← history w hi,height_reverse]

#print axioms av_chrono
#print axioms chrono_site
end
end KiwiLean.P5a.Replay
