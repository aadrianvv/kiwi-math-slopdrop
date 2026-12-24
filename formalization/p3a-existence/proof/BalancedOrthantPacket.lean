import OrthantRayGradeFormula

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def rayFirstGrade {σ : Type*} [Fintype σ] (a v x : σ→ℕ) : ℕ :=
  if h : rayAllowed a v x then latticeGrade (a+orthantRayStart a v x h • v) else 0

noncomputable def orthantRayPacketMass {σ ι : Type*} [Fintype σ]
    (I : Finset ι) (a : ι→σ→ℕ) (v x : σ→ℕ) (c : ι→ℤ) : ℚ :=
  -((∑ i∈I.filter (fun i => rayAllowed (a i) v x),c i*(rayFirstGrade (a i) v x:ℤ):ℤ):ℚ)/
    (latticeGrade v:ℚ)

theorem balanced_orthant_ray_packet_average {σ ι : Type*} [Fintype σ]
    (I : Finset ι) (a : ι→σ→ℕ) (v x : σ→ℕ) (c : ι→ℤ)
    (hp : 0<latticeGrade v)
    (hc : ∑ i∈I.filter (fun i => rayAllowed (a i) v x),c i=0) :
    StableBlockAverage (latticeGrade v)
      (orthantGradeSum (fun y => ∑ i∈I,rayIndicator (a i) v (c i) y) x)
      (orthantRayPacketMass I a v x c) := by
  classical
  let J := I.filter (fun i => rayAllowed (a i) v x)
  let p := latticeGrade v
  let A (i : ι) := rayFirstGrade (a i) v x
  let T := ∑ i∈J,A i
  have H (t : ℕ) (ht : T≤t) :
      orthantGradeSum (fun y => ∑ i∈I,rayIndicator (a i) v (c i) y) x t =
      ∑ i∈J,c i*(((t:ℤ)-(A i:ℤ))/(p:ℤ)+1) := by
    rw [orthantGradeSum_sum]
    change _ = ∑ i∈I.filter (fun i => rayAllowed (a i) v x), _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : rayAllowed (a i) v x
    · rw [ite_eq_left h]
      have hA : A i=latticeGrade (a i+orthantRayStart (a i) v x h • v) := by
        unfold A rayFirstGrade
        rw [dite_eq_left h]
      have hh : A i≤t := (Finset.single_le_sum (fun j _ => Nat.zero_le (A j))
        (Finset.mem_filter.mpr ⟨hi,h⟩)).trans ht
      rw [orthantGradeSum_ray_formula _ _ _ _ _ hp h (hA ▸ hh),←hA,
        Int.natCast_ediv,Nat.cast_sub hh]
    · rw [ite_eq_right h,orthantGradeSum_ray_forbidden _ _ _ _ _ h]
  refine ⟨T,fun t ht => ?_⟩
  have hh (j : ℕ) := H (t+j) (ht.trans (Nat.le_add_right _ _))
  simp_rw [hh,Nat.cast_add]
  rw [balanced_progression_average J p hp (fun i => (A i:ℤ)) c hc (t:ℤ)]
  change ((-(∑ i∈J,c i*(A i:ℤ)):ℤ):ℚ) =
    (p:ℚ)*(-((∑ i∈J,c i*(A i:ℤ):ℤ):ℚ)/(p:ℚ))
  push_cast
  have hpn : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  field_simp [hpn]

#print axioms balanced_orthant_ray_packet_average
end KiwiLean.P3a
