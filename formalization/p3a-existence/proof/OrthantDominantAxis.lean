import DirectionalAxisPeriod

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem orthantRayStart_dominant_axis {σ : Type*} [Fintype σ]
    (a v x : σ→ℕ) (r : σ) (hr : 0<v r)
    (hzero : ∀ i,v i=0 → x i=0)
    (hgap : ∀ i,i≠r → v r*x i≤v i*(x r-a r)) :
    orthantRayStart a v x (fun i hi => by rw [hzero i hi]; exact Nat.zero_le _) =
      orthantRayStart a v (orthantAxis r (x r)) (orthantAxis_allowed a v r hr (x r)) := by
  let hx : rayAllowed a v x := fun i hi => by rw [hzero i hi]; exact Nat.zero_le _
  let hy := orthantAxis_allowed a v r hr (x r)
  let k := orthantRayStart a v (orthantAxis r (x r)) hy
  let l := orthantRayStart a v x hx
  change l=k
  have H := (orthantRayStart_iff a v (orthantAxis r (x r)) hy k).mpr le_rfl
  have Hr := H r
  change orthantAxis r (x r) r≤a r+k*v r at Hr
  simp only [orthantAxis,ite_true] at Hr
  have H' := (orthantRayStart_iff a v x hx l).mpr le_rfl
  apply le_antisymm
  · apply (orthantRayStart_iff a v x hx k).mp
    intro i
    change x i≤a i+k*v i
    by_cases h : i=r
    · simpa only [h] using Hr
    · have hp : x r-a r≤k*v r := by omega
      have hh := (hgap i h).trans (Nat.mul_le_mul_left (v i) hp)
      have he : v i*(k*v r)=v r*(k*v i) := by ring
      rw [he] at hh
      exact (Nat.le_of_mul_le_mul_left hh hr).trans (Nat.le_add_left _ _)
  · apply (orthantRayStart_iff a v (orthantAxis r (x r)) hy l).mp
    intro i
    by_cases h : i=r
    · subst i
      simpa only [orthantAxis,ite_true] using H' r
    · simp [orthantAxis,h]

theorem directional_orthant_dominant_axis {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (m : ℕ) (hm : 0<m) (P : MvPolynomial σ ℤ)
    (x : σ→ℕ) (r : σ) (hr : 0<u r)
    (hzero : ∀ i,u i=0 → x i=0)
    (hgap : ∀ a∈P.support,∀ i,i≠r → u r*x i≤u i*(x r-a r)) :
    directionalOrthantTail m u P x=directionalOrthantTail m u P (orthantAxis r (x r)) := by
  classical
  let v : σ→ℕ := ⇑(m • u)
  have hv : 0<v r := Nat.mul_pos hm hr
  have hz (i : σ) (hi : v i=0) : x i=0 := by
    change m*u i=0 at hi
    exact hzero i ((mul_eq_zero.mp hi).resolve_left hm.ne')
  have hf : P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) v x)=P.support :=
    Finset.filter_eq_self.mpr (fun _ _ i h => by rw [hz i h]; exact Nat.zero_le _)
  have hy : P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) v (orthantAxis r (x r)))=P.support :=
    Finset.filter_eq_self.mpr (fun a _ => orthantAxis_allowed (⇑a) v r hv (x r))
  unfold directionalOrthantTail orthantRayPacketMass
  change -((∑ a∈P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) v x),_ : ℤ):ℚ)/(latticeGrade v:ℚ) =
    -((∑ a∈P.support.filter (fun a : σ→₀ℕ => rayAllowed (⇑a) v (orthantAxis r (x r))),_ : ℤ):ℚ)/
      (latticeGrade v:ℚ)
  rw [hf,hy]
  have H (a : σ→₀ℕ) (ha : a∈P.support) : rayFirstGrade (⇑a) v x =
      rayFirstGrade (⇑a) v (orthantAxis r (x r)) := by
    have hh : rayAllowed (⇑a) v x := fun i hi => by rw [hz i hi]; exact Nat.zero_le _
    rw [rayFirstGrade,rayFirstGrade,dite_eq_left hh,
      dite_eq_left (orthantAxis_allowed (⇑a) v r hv (x r))]
    congr 3
    apply orthantRayStart_dominant_axis (⇑a) v x r hv hz
    intro i hi
    change (m*u r)*x i≤(m*u i)*(x r-a r)
    simp only [mul_assoc]
    exact Nat.mul_le_mul_left m (hgap a ha i hi)
  rw [Finset.sum_congr rfl (fun a ha => by rw [H a ha])]

#print axioms directional_orthant_dominant_axis
end KiwiLean.P3a
