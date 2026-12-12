import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
namespace KiwiLean.P3a

/-- If every coset contributes a multiple of the total mass of a positive
integer sum of monomials, all terms lie in one coset. Repetitions are allowed. -/
theorem coset_constant_of_full_divisibility {ι κ : Type*} [Fintype ι]
    (c : ι→κ) (h : ∀ k : κ, let _ := Classical.decEq κ
      Fintype.card ι ∣ (Finset.univ.filter (fun i=>c i=k)).card) :
    ∀ i j, c i=c j := by
  classical
  intro i j
  let S := Finset.univ.filter (fun l=>c l=c i)
  have he : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hc : Fintype.card ι≤S.card :=
    Nat.le_of_dvd (Finset.card_pos.mpr ⟨i,he⟩) (h (c i))
  have hs : S=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hc)
  exact ((Finset.mem_filter.mp (show j∈S from hs.symm ▸ Finset.mem_univ j)).2).symm

/-- Once a finite family of nonnegative valuation vectors is confined to an
affine line in a nonnegative integral direction, gcd one removes the offset.
This step allows zero coordinates in the direction. -/
theorem affine_valuations_are_forward_powers {ι σ : Type*} [Fintype ι] [Nonempty ι]
    (v : ι→σ→ℤ) (u w : σ→ℤ) (t : ι→ℤ)
    (hu : ∀ s, 0≤u s) (hv : ∀ i s, 0≤v i s)
    (hgcd : ∀ s, ∃ i,v i s=0)
    (hline : ∀ i s,v i s=w s+t i*u s) :
    ∃ (i0 : ι) (k : ι→ℕ), k i0=0 ∧ ∀ i s,v i s=(k i:ℤ)*u s := by
  classical
  obtain ⟨i0,_,hmin⟩ := Finset.exists_min_image Finset.univ t Finset.univ_nonempty
  have h0 (s : σ) : v i0 s=0 := by
    obtain ⟨j,hj⟩ := hgcd s
    have H := mul_le_mul_of_nonneg_right (hmin j (Finset.mem_univ j)) (hu s)
    rw [hline] at hj ⊢
    have h := hv i0 s
    rw [hline] at h
    linarith
  let k (i : ι) := (t i-t i0).toNat
  refine ⟨i0,k,by simp [k],fun i s=>?_⟩
  have e : (k i:ℤ)=t i-t i0 := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i (Finset.mem_univ i)))
  rw [e,hline,sub_mul]
  have h := h0 s
  rw [hline] at h
  linarith

#print axioms affine_valuations_are_forward_powers
#print axioms coset_constant_of_full_divisibility
end KiwiLean.P3a
