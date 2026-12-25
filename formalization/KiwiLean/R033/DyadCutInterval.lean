import KiwiLean.R033.PrefixCutGeometry
import Mathlib.Algebra.BigOperators.Intervals
/-! Honest cropped dyadic interval of coefficient sites. It starts at the
chosen cutoff row and stops at the actual finite prefix, not at the next
complete dyadic boundary. Valid also for empty rows and partial blocks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset
def clippedLength (h i:ℕ):ℕ:=min (2^i*2) (h-firstDyadSite i)

theorem clipped_row_interval (f:ℕ→ℝ)(h i:ℕ):
    (∑j∈range (clippedLength h i),f (firstDyadSite i+j))=
       (∑j∈range (min h (firstDyadSite (i+1))),f j)-
       (∑j∈range (min h (firstDyadSite i)),f j):=by
  let s:=firstDyadSite i
  let q:=2^i*2
  rw [firstDyad_next]
  change (∑j∈range (min q (h-s)),f (s+j))=(∑j∈range (min h (s+q)),f j)-(∑j∈range (min h s),f j)
  by_cases a:h≤s
  · rw [Nat.sub_eq_zero_of_le a,min_eq_right (Nat.zero_le _),min_eq_left (show h≤s+q by omega),min_eq_left a]
    simp
  · have eq:min h (s+q)=s+min q (h-s):=by omega
    rw [eq,min_eq_right (by omega:s≤h),sum_range_add]
    ring

theorem dyad_interval_partition (f:ℕ→ℝ)(J N h:ℕ)(jN:J≤N)(jh:firstDyadSite J≤h)(hn:h≤firstDyadSite N):
    (∑j∈Ico (firstDyadSite J) h,f j)=
    ∑i∈Ico J N,∑j∈range (clippedLength h i),f (firstDyadSite i+j):=by
  let F:=fun i:ℕ=>∑j∈range (min h (firstDyadSite i)),f j
  have E:∀m:ℕ,J≤m→(∑i∈Ico J m,(F (i+1)-F i))=F m-F J:=by
    intro m jm
    induction m,jm using Nat.le_induction with
    | base=>simp
    | succ m jm ih=>rw [sum_Ico_succ_top jm,ih];ring
  have H:=E N jN
  simp_rw [clipped_row_interval]
  rw [sum_Ico_eq_sub f jh]
  simpa only [F,min_eq_left hn,min_eq_right jh] using H.symm

#print axioms dyad_interval_partition
end KiwiLean.R033
