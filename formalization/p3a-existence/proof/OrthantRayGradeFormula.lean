import FiniteGradeOrthantSum
import SameDirectionDisjointRays
import StableBlockAverage

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def rayIndicator {σ : Type*} (a v : σ→ℕ) (c : ℤ)
    (x : σ→ℕ) : ℤ := if onLatticeRay a v x then c else 0

theorem orthantGradeSum_ray_forbidden {σ : Type*} [Fintype σ]
    (a v x : σ→ℕ) (c : ℤ) (T : ℕ) (h : ¬rayAllowed a v x) :
    orthantGradeSum (rayIndicator a v c) x T=0 := by
  apply Finset.sum_eq_zero
  intro b hb
  unfold rayIndicator
  apply ite_eq_right
  rintro ⟨k,rfl⟩
  exact h ((rayAllowed_iff_eventual a v x).mpr ⟨k,(Finset.mem_filter.mp hb).2⟩)

theorem orthantGradeSum_ray_formula {σ : Type*} [Fintype σ]
    (a v x : σ→ℕ) (c : ℤ) (T : ℕ) (hp : 0<latticeGrade v) (h : rayAllowed a v x)
    (hT : latticeGrade (a+orthantRayStart a v x h • v)≤T) :
    orthantGradeSum (rayIndicator a v c) x T =
      c * (((T-latticeGrade (a+orthantRayStart a v x h • v))/latticeGrade v:ℕ)+1 : ℤ) := by
  classical
  let K := orthantRayStart a v x h
  let p := latticeGrade v
  let A := latticeGrade (a+K • v)
  have hTA : A≤T := hT
  have hp' : 0<p := hp
  have he (k : ℕ) : latticeGrade (a+(K+k) • v)=A+k*p := by
    dsimp only [A,p]
    rw [latticeGrade_add,latticeGrade_add,latticeGrade_nsmul,latticeGrade_nsmul,add_mul,add_assoc]
  have hX (k : ℕ) : x≤a+(K+k) • v :=
    (orthantRayStart_iff a v x h _).mpr (Nat.le_add_right _ _)
  let L := ((latticeGradeBall T).filter (fun a => x≤a)).filter (fun b => onLatticeRay a v b)
  let J := Finset.range ((T-A)/p+1)
  have hcard : (∑ b∈L,c) = ∑ k∈J,c := by
    symm
    refine Finset.sum_bij (fun k _ => a+(K+k) • v) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' : k*p≤T-A := (Nat.le_div_iff_mul_le hp').mp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,hX k⟩,K+k,rfl⟩
      rw [mem_latticeGradeBall,he]
      omega
    · intro k _ l _ hk
      have H := congrArg latticeGrade hk
      rw [he,he] at H
      exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel H)
    · intro b hb
      obtain ⟨hbt,k,rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbt,hbx⟩ := Finset.mem_filter.mp hbt
      have hK := (orthantRayStart_iff a v x h k).mp hbx
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hK
      refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp').mpr ?_)),rfl⟩
      rw [mem_latticeGradeBall,he] at hbt
      omega
    · intro _ _
      rfl
  unfold orthantGradeSum rayIndicator
  rw [←Finset.sum_filter]
  change (∑ b∈L,c)=_
  rw [hcard,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

#print axioms orthantGradeSum_ray_formula
end KiwiLean.P3a
