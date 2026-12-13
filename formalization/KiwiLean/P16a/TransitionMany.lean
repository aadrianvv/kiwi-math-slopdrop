module

public import KiwiLean.P16a.TransitionManyWitness
public import KiwiLean.P16a.TransitionRectangle

/-! A complete rectangle of blocks of prime divisors. Only the cofactors
with at least g prime divisors enter the pigeonhole bound. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Real

theorem transition_many {n s R r g a b : ℕ} {u z ρ τ : ℝ} {A : Finset ℕ}
    (hn : 1 ≤ log n) (hA : A ⊆ Icc 1 n) (hs : 1 ≤ s) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hp : ∀ m ∈ A, ∃ X Y Z : ℕ, m = X*Y*Z ∧ exp ((s:ℝ)*z*u) ≤ X ∧ exp (z*u) ≤ Y ∧
      X.primeFactors.card ≤ a ∧ Y.primeFactors.card ≤ b ∧ Z.primeFactors.card ≤ r ∧
      g ≤ Z.primeFactors.card)
    (ht : ∀ M : ℕ, M ≤ n → (#{x ∈ Icc 1 M | g ≤ x.primeFactors.card}:ℝ) ≤ M*τ)
    (ha : ρ*(4*log n)^2*n*τ ≤ A.card)
    (h₀ : 4*(s:ℝ)^2 ≤ ρ*(exp (z*u)/2))
    (h₁ : ((R/s+1:ℕ):ℝ) ≤ (ρ/2)^s * (exp ((s:ℝ)*z*u)/2))
    (hc : r+a*(R/s+1)+b*s ≤ R) :
    Witness A R := by
  choose! X Y Z he hx hy hxa hyb hzr hzg using hp
  let p (m : ℕ) : Fin 2 → ℕ := Fin.cons (Y m) (fun _ : Fin 1 => X m)
  let low : Fin 2 → ℝ := Fin.cons (exp (z*u)) (fun _ : Fin 1 => exp ((s:ℝ)*z*u))
  let C (M : ℕ) := (Icc 1 M).filter fun x => g ≤ x.primeFactors.card
  have hz (m) (hm : m ∈ A) : 0 < Z m := by
    have hu := (mem_Icc.mp (hA hm)).1
    rw [he m hm] at hu
    exact Nat.pos_of_mul_pos_left hu
  have hd (m) (hm : m ∈ A) (i : Fin 2) :
      0 < p m i ∧ p m i ≤ n ∧ low i ≤ p m i := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hm)
    have h₁ : X m ∣ m := by
      conv_rhs => rw [he m hm]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h₂ : Y m ∣ m := by
      conv_rhs => rw [he m hm]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    fin_cases i
    · exact ⟨Nat.pos_of_dvd_of_pos h₂ hl,(Nat.le_of_dvd hl h₂).trans hu,hy m hm⟩
    · exact ⟨Nat.pos_of_dvd_of_pos h₁ hl,(Nat.le_of_dvd hl h₁).trans hu,hx m hm⟩
  have hv (m) (hm : m ∈ A) : Z m * (∏ i, p m i) = m := by
    rw [Fin.prod_univ_two]
    change Z m * (Y m * X m) = m
    exact (by ac_rfl : Z m * (Y m * X m) = X m * Y m * Z m).trans (he m hm).symm
  have hm (m) (h : m ∈ A) (M) (hl : Z m ≤ M) : Z m ∈ C M :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hz m h,hl⟩,hzg m h⟩
  obtain ⟨B,v,S,hB,hv',hS,hl,hsub,hden⟩ :=
    QuantileMany.density_with hn hA hρ hτ ha hd hv ht hm
  obtain ⟨T,ht₀,ht₁,hrect⟩ := transition_rectangle hS hsub hρ hden
    (h₀.trans (mul_le_mul_of_nonneg_left (hl 0) hρ.le))
    (h₁.trans (mul_le_mul_of_nonneg_left (hl 1) (by positivity)))
  refine TransitionMany.witness (v := v) hA hB ?_ hc hs ht₀ ht₁ hrect
  intro m h
  rw [← hv' m h]
  exact ⟨he m (hB h),hxa m (hB h),hyb m (hB h),hzr m (hB h)⟩

end KiwiLean.P16a
