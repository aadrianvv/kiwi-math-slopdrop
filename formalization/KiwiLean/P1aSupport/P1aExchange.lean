module

public import KiwiLean.P1aSupport.P1aContinuousAllocation

@[expose] public section

namespace KiwiLean.P1a
open Set
open scoped BigOperators

private def signedCoordinate {A : Type*} [DecidableEq A] (a b x : A) : ℝ :=
  (if x=a then 1 else 0)-(if x=b then 1 else 0)

private theorem sum_signedCoordinate_mul {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) (f : A→ℝ) : ∑ x,signedCoordinate a b x*f x = f a-f b := by
  simp [signedCoordinate,sub_mul,Finset.sum_sub_distrib,ite_mul]

private theorem sum_signedCoordinate {A : Type*} [Fintype A] [DecidableEq A]
    (a b : A) : ∑ x,signedCoordinate a b x = 0 := by
  simpa only [mul_one,sub_self] using sum_signedCoordinate_mul a b (fun _ => 1)

private theorem sum_abs_signedCoordinate {A : Type*} [Fintype A] [DecidableEq A]
    {a b : A} (h : a≠b) : ∑ x,|signedCoordinate a b x| = 2 := by
  have H (x : A) : |signedCoordinate a b x|=(if x=a then 1 else 0)+(if x=b then 1 else 0) := by
    by_cases ha : x=a <;> by_cases hb : x=b
    · exact (h (ha.symm.trans hb)).elim
    · simp [signedCoordinate,ha,h]
    · simp [signedCoordinate,hb,Ne.symm h]
    · simp [signedCoordinate,ha,hb]
  simp_rw [H,Finset.sum_add_distrib]
  norm_num

/-- Two eligible points in different cells satisfy approximate two-cycle
optimality. This is obtained by increasing a two-by-two exchange at the
balanced quadratic optimum. The error bound is independent of how small
the positive entries are. -/
theorem balanced_two_cycle_bound
    {P X : Type*} [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X]
    {k : ℕ} (τ : ℝ) (hτ : 0≤τ) (score u : P→X→ℝ)
    (hu : u∈BalancedAlloc k) (hm : IsMaxOn (balancedEnergy τ score) (BalancedAlloc k) u)
    (l m : P) (x y : X) (hlm : l≠m)
    (hx : 0<u l x) (hy : 0<u m y) :
    score m x+score l y-(score l x+score m y)≤8*τ := by
  by_cases hxy : x=y
  · subst y; linarith
  let δ := min (u l x) (u m y)
  have hδ : 0<δ := lt_min hx hy
  let r := signedCoordinate m l
  let c := signedCoordinate x y
  let v (i : P) (z : X) := u i z+δ*r i*c z
  have cv (i : P) : ∑ z,v i z=k := by
    simp [v,Finset.sum_add_distrib,←Finset.mul_sum,c,sum_signedCoordinate,hu.2.2]
  have pv (z : X) : ∑ i,v i z=1 := by
    simp only [v,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hu.2.1,r,sum_signedCoordinate,mul_zero,zero_mul,add_zero]
  have hn (i : P) (z : X) : 0≤v i z := by
    have H := (hu.1 i z).1
    have hd1 : δ≤u l x := min_le_left _ _
    have hd2 : δ≤u m y := min_le_right _ _
    by_cases hi : i=l
    · subst i
      by_cases hz : z=x
      · subst z; simpa [v,r,c,signedCoordinate,hlm,hxy] using sub_nonneg.mpr hd1
      · by_cases hz' : z=y
        · subst z
          have hp : 0≤u l y+δ := add_nonneg H hδ.le
          simpa [v,r,c,signedCoordinate,hlm,Ne.symm hxy,mul_neg,mul_one,sub_zero] using hp
        · simpa [v,r,c,signedCoordinate,hlm,hz,hz'] using H
    · by_cases hi' : i=m
      · subst i
        by_cases hz : z=x
        · subst z
          have hp : 0≤u m x+δ := add_nonneg H hδ.le
          simpa [v,r,c,signedCoordinate,Ne.symm hlm,hxy] using hp
        · by_cases hz' : z=y
          · subst z; simpa [v,r,c,signedCoordinate,Ne.symm hlm,Ne.symm hxy] using sub_nonneg.mpr hd2
          · simpa [v,r,c,signedCoordinate,Ne.symm hlm,hz,hz'] using H
      · simpa [v,r,c,signedCoordinate,hi,hi'] using H
  have hv : v∈BalancedAlloc k := by
    refine ⟨fun i z => ⟨hn i z,?_⟩,pv,cv⟩
    simpa only [pv] using Finset.single_le_sum (f := fun i => v i z) (fun j _ => hn j z) (Finset.mem_univ i)
  have hmax : balancedEnergy τ score v≤balancedEnergy τ score u := hm hv
  have hL : (∑ i,∑ z,score i z*(v i z-u i z)) =
      δ*(score m x+score l y-(score l x+score m y)) := by
    calc
      _ = ∑ i, δ*r i*(∑ z,c z*score i z) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        dsimp [v]
        ring
      _ = _ := by
        simp_rw [c,sum_signedCoordinate_mul, mul_assoc,←Finset.mul_sum,r,sum_signedCoordinate_mul]
        ring
  have hA : (∑ i,∑ z,|v i z-u i z|)=4*δ := by
    have he (i : P) (z : X) : |v i z-u i z|= δ * |r i| * |c z| := by
      simp only [v,add_sub_cancel_left,abs_mul,abs_of_pos hδ]
    have hr : (∑ i, |r i|)=2 := sum_abs_signedCoordinate (Ne.symm hlm)
    have hc : (∑ z, |c z|)=2 := sum_abs_signedCoordinate hxy
    calc
      _ = ∑ i,δ*|r i| * (∑ z, |c z|) := by
        simp_rw [he,Finset.mul_sum]
      _ = 4*δ := by
        rw [hc,←Finset.sum_mul,←Finset.mul_sum,hr]
        ring
  have hS (i : P) (z : X) : (v i z)^2-(u i z)^2 ≤ 2 * |v i z-u i z| := by
    have hnn := (hv.1 i z).1
    have huu := (hu.1 i z).1
    have hb := (hv.1 i z).2
    have hc := (hu.1 i z).2
    calc
      _ = (v i z-u i z)*(v i z+u i z) := by ring
      _ ≤ |v i z-u i z| * (v i z+u i z) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hSS : (∑ i,∑ z,((v i z)^2-(u i z)^2))≤8*δ := by
    calc
      _ ≤ ∑ i,∑ z,2 * |v i z-u i z| := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun z _ => hS i z
      _ = _ := by simp_rw [←Finset.mul_sum]; rw [hA]; ring
  have hD : balancedEnergy τ score v-balancedEnergy τ score u =
      (∑ i,∑ z,score i z*(v i z-u i z)) - τ*(∑ i,∑ z,((v i z)^2-(u i z)^2)) := by
    unfold balancedEnergy
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro z _
    ring
  have H : δ*(score m x+score l y-(score l x+score m y))≤δ*(8*τ) := by
    rw [hL] at hD
    have hh := mul_le_mul_of_nonneg_left hSS hτ
    nlinarith
  exact le_of_mul_le_mul_left H hδ

#print axioms balanced_two_cycle_bound
end KiwiLean.P1a
