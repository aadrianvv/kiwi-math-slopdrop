import KiwiLean.R404.RingDyadicGridGeometry
/-! A whole continuum of possible contact angles is covered; the final
event need not arrive exactly at one of our dyadic marks. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Real
theorem interval_grid_cover (a:ℝ){h:ℝ}(hp:0<h)(m:ℕ)(hm:0<m){t:ℝ}
   (lo:a≤t)(hi:t≤a+(m:ℝ)*h):∃j<m,|gridMark a h j-t|≤h/2:=by
  induction m with
  | zero=>omega
  | succ m rec=>
    by_cases earlier:t≤a+(m:ℝ)*h
    · by_cases mp:0<m
      · obtain ⟨j,lt,yes⟩:=rec mp earlier
        exact ⟨j,Nat.lt_trans lt (Nat.lt_succ_self _),yes⟩
      · have mz:m=0:=by omega
        subst m
        refine ⟨0,Nat.zero_lt_succ _,?_⟩
        rw [abs_le]
        simp only [gridMark,Nat.cast_zero,zero_add,zero_mul,add_zero] at earlier ⊢
        constructor <;> linarith only [lo,earlier,hp]
    · refine ⟨m,Nat.lt_succ_self _,?_⟩
      rw [abs_le]
      simp only [gridMark,Nat.cast_succ] at hi ⊢
      constructor <;> nlinarith only [lo,hi,lt_of_not_ge earlier,hp]
#print axioms interval_grid_cover
end KiwiLean.R404.RingTransfer
