import KiwiLean.R404.Dec23GPSDyadicCount

/-! The physical finite three-zone fee with only a *fixed inner*
unmarked sharp arm bound plus a coarser all-inner-radii exponent. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem critical_row_count (event:ℕ→ℕ→Set Config)
    (dom:∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈event S T)
    (p q:Bias)
    (fee:∀{s S t T:ℕ},4*s≤S→1≤T→4*T<t→((siteLaw p).prod (siteLaw q)).real
      {b:Config×Config|wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)} ≤
      ∑z:middleSites S T,shellFee p q z (2^idx z) s t)
    (i j:ℕ) (wide:i+5<j) (F:ℕ→ℝ) (nn:∀n,0≤F n)
    (cost:∀n z,shellFee p q z (2^n) (2^i) (2^j)≤F n):
    ((siteLaw p).prod (siteLaw q)).real (armZone 0 (2^i) (2^j))≤
      (siteLaw p).real (event (4*2^i) (2^(j-3)))+∑n∈Ico i j,25*4^n*F n:=by
  let s:ℕ:=2^i;let t:ℕ:=2^j
  let S:=4*s
  let T:ℕ:=2^(j-3)
  have spos : 1≤s := Nat.one_le_pow _ _ (by decide)
  have Tpos : 1≤T := Nat.one_le_pow _ _ (by decide)
  have t8 : t=8*T := by
    change 2^j=8*2^(j-3)
    conv_lhs=>rw [show j=(j-3)+3 by omega,pow_add]
    omega
  have muls : 8*s≤T := by
    have H := Nat.pow_le_pow_right (by decide : 0<2) (show i+3≤j-3 by omega)
    rw [pow_add] at H; norm_num only [s,T,show (2:ℕ)^3=8 by decide,mul_comm (8:ℕ)] at H ⊢; exact H
  let set := armZone 0 s t
  let bad : PairEvent := {b | wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)}
  let mid := event S T
  have union : set⊆(Prod.fst ⁻¹' mid)∪bad := by
    intro b h
    by_cases st : wildcard 0 S T b.1 (fun _=>false)
    · exact Or.inl (dom (by dsimp [S];omega : 1≤S) (by dsimp [S];omega : S+1<T) b.1 st)
    · exact Or.inr ⟨h,st⟩
  let μ:=(siteLaw p).prod (siteLaw q)
  have price := fee (s:=s) (S:=S) (t:=t) (T:=T) le_rfl Tpos (by omega)
  have index (z : middleSites S T) : idx z∈Finset.Ico i j := by
    have x : z.val∈band 0 S T := (finite_band _ _ _).mem_toFinset.mp z.prop
    have range:=idx_control z
    have zlo : S<latticeDist 0 z := lt_of_not_ge x.2
    have zhi : latticeDist 0 z≤T := x.1
    refine Finset.mem_Ico.mpr ⟨?_,Nat.log_lt_of_lt_pow (by omega) (by omega : latticeDist 0 z<t)⟩
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0<2) h.le
    change 2^idx z≤s at H
    dsimp only [S] at zlo;omega

  have zbd:μ.real bad≤∑n∈Ico i j,25*4^n*F n:=by
    exact (price.trans (Finset.sum_le_sum (fun z _=>cost (idx z) z.val))).trans (dyadic_sum_on S T (Ico i j) index F nn)
  have pre:μ.real (Prod.fst ⁻¹' mid)=(siteLaw p).real mid:=by
    dsimp only [μ];rw [←Set.prod_univ,measureReal_prod_prod,probReal_univ,mul_one]
  exact ((measureReal_mono (μ:=μ) union).trans (measureReal_union_le _ _)).trans (add_le_add pre.le zbd)
#print axioms critical_row_count
end KiwiLean.R404.Triangular.GPSLocal
