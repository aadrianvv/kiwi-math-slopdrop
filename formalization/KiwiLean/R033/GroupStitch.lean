import KiwiLean.R033.MaximalPath
/-! Stitch actual coupled group totals into a simultaneous, every-prefix
coupling. Within each group only the two separate maxima are used; no
unsupported independence between the coupled paths is needed.-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real

def groupPart (u:ℕ→ℝ) (l g:ℕ) (j:ℕ):ℝ:=u (g*l+j)
def groupDiff (u v:ℕ→ℝ) (l g:ℕ):ℝ:=pref (groupPart u l g) l-pref (groupPart v l g) l
def withinFourth (u:ℕ→ℝ) (l m:ℕ):ℝ:=∑g∈range (m+1),(runAbs (groupPart u l g) l)^4

theorem prefix_flatten (u:ℕ→ℝ) (l g j:ℕ):
    pref u (g*l+j)=pref (fun i=>pref (groupPart u l i) l) g+pref (groupPart u l g) j:=by
  have E(n:ℕ):pref u (n*l)=pref (fun i=>pref (groupPart u l i) l) n:=by
    induction n with
    | zero=>simp [pref]
    | succ n ih=>
      rw [Nat.succ_mul,show pref u (n*l+l)=pref u (n*l)+pref (groupPart u l n) l from Finset.sum_range_add u _ _,ih,pref_succ]
  rw [←E]
  exact Finset.sum_range_add u _ _

theorem runAbs_witness (u:ℕ→ℝ) (n:ℕ):∃j≤n,runAbs u n=|pref u j|:=by
  induction n with
  | zero=>exact ⟨0,le_rfl,by simp [runAbs,pref]⟩
  | succ n ih=>
    by_cases h:runAbs u n≤|pref u (n+1)|
    · exact ⟨n+1,le_rfl,max_eq_right h⟩
    · obtain ⟨j,hj,H⟩:=ih
      exact ⟨j,hj.trans (Nat.le_succ n),(max_eq_left (le_of_not_ge h)).trans H⟩

theorem group_within_sq (u:ℕ→ℝ) {l g m:ℕ} (gm:g≤m):
    (runAbs (groupPart u l g) l)^2≤√(withinFourth u l m):=by
  apply Real.le_sqrt_of_sq_le
  have H:=Finset.single_le_sum (f:=fun i=>(runAbs (groupPart u l i) l)^4) (s:=range (m+1))
    (fun i _=>by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le gm))
  change _ ≤ ∑i∈range (m+1),(runAbs (groupPart u l i) l)^4
  nlinarith only [H]

theorem stitched_path (u v:ℕ→ℝ) {l:ℕ} (hl:0<l) (m:ℕ):
    (runAbs (fun j=>u j-v j) (m*l))^2≤3*((runAbs (groupDiff u v l) m)^2+
      √(withinFourth u l m)+√(withinFourth v l m)):=by
  obtain ⟨k,hk,e⟩:=runAbs_witness (fun j=>u j-v j) (m*l)
  let g:=k/l;let j:=k%l
  have gm:g≤m:=by dsimp only [g];simpa only [Nat.mul_div_left _ hl] using (Nat.div_le_div_right (c:=l) hk)
  have jl:j≤l:=(Nat.mod_lt k hl).le
  have decomp:g*l+j=k:=Nat.div_add_mod' k l
  let A:=runAbs (groupDiff u v l) m
  let B:=runAbs (groupPart u l g) l
  let C:=runAbs (groupPart v l g) l
  have G:pref (fun z=>u z-v z) k=pref (groupDiff u v l) g+pref (groupPart u l g) j-pref (groupPart v l g) j:=by
    rw [←decomp,prefix_flatten]
    simp only [pref,groupDiff,groupPart,Finset.sum_sub_distrib];ring
  have approx:|pref (fun z=>u z-v z) k|≤A+B+C:=by
    rw [G]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      (pref_le_runAbs _ gm) (pref_le_runAbs _ jl))) (pref_le_runAbs _ jl))
  have U:=pow_le_pow_left₀ (abs_nonneg _) approx 2
  have BB:B^2≤√(withinFourth u l m):=group_within_sq _ gm
  have CC:C^2≤√(withinFourth v l m):=group_within_sq _ gm
  rw [e]
  nlinarith only [U,BB,CC,sq_nonneg (A-B),sq_nonneg (A-C),sq_nonneg (B-C)]
#print axioms stitched_path
end KiwiLean.R033
