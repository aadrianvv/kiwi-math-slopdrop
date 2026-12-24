import AffineEndpointSummation

namespace KiwiLean.P3a
open scoped BigOperators Classical

def intAffineZero {σ : Type*} : IntAffine σ := ⟨fun _ => 0,0⟩

@[simp] theorem eval_intAffineZero {σ : Type*} [Fintype σ] (x : σ→ℤ) :
    (intAffineZero : IntAffine σ).eval x=0 := by simp [intAffineZero,IntAffine.eval]

noncomputable def IntAffine.grid {σ : Type*} [Fintype σ] (f : IntAffine σ) (r : σ→ℤ) (M : ℤ) :
    IntAffine σ := ⟨fun i => M*f.slope i,f.eval r⟩

theorem IntAffine.eval_grid {σ : Type*} [Fintype σ] (f : IntAffine σ)
    (r x : σ→ℤ) (M : ℤ) :
    (f.grid r M).eval x=f.eval (fun i => r i+M*x i) := by
  simp only [IntAffine.grid,IntAffine.eval,mul_add,Finset.sum_add_distrib]
  have H : (∑ i,M*f.slope i*x i) = ∑ i,f.slope i*(M*x i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [H]
  ring

noncomputable def lowerCandidates {ι : Type*} (I : Finset ι) (s : ι→ℤ) :
    Finset (Option ι) := insert none ((I.filter (fun i => 0<s i)).image some)

noncomputable def upperCandidates {ι : Type*} (I : Finset ι) (s : ι→ℤ) :
    Finset (Option ι) := insert none ((I.filter (fun i => s i<0)).image some)

@[simp] theorem none_mem_lowerCandidates {ι : Type*} (I : Finset ι) (s : ι→ℤ) :
    none∈lowerCandidates I s := by simp [lowerCandidates]

@[simp] theorem none_mem_upperCandidates {ι : Type*} (I : Finset ι) (s : ι→ℤ) :
    none∈upperCandidates I s := by simp [upperCandidates]

@[simp] theorem some_mem_lowerCandidates {ι : Type*} (I : Finset ι) (s : ι→ℤ) (i : ι) :
    some i∈lowerCandidates I s ↔ i∈I ∧ 0<s i := by
  simp [lowerCandidates,Finset.mem_image]

@[simp] theorem some_mem_upperCandidates {ι : Type*} (I : Finset ι) (s : ι→ℤ) (i : ι) :
    some i∈upperCandidates I s ↔ i∈I ∧ s i<0 := by
  simp [upperCandidates,Finset.mem_image]

noncomputable def lowerGridCandidates {σ ι : Type*} [Fintype σ]
    (s : ι→ℤ) (b : ι→IntAffine σ) (r : σ→ℤ) (M : ℤ) :
    Option ι→IntAffine σ :=
  fun o => o.elim intAffineZero (fun i => intAffineZero.subOffset ((b i).residueFloor r M (s i)) 0)

noncomputable def upperGridCandidates {σ ι : Type*} [Fintype σ]
    (s : ι→ℤ) (b : ι→IntAffine σ) (U : IntAffine σ) (r : σ→ℤ) (M : ℤ) :
    Option ι→IntAffine σ :=
  fun o => o.elim (U.grid r M) (fun i => (b i).residueFloor r M (-s i))

noncomputable def zeroGridGuards {σ ι : Type*} [Fintype σ]
    (I : Finset ι) (s : ι→ℤ) (b : ι→IntAffine σ) (r : σ→ℤ) (M : ℤ) : Finset (IntAffine σ) :=
  (I.filter (fun i => s i=0)).image (fun i => (b i).grid r M)

theorem affine_rounded_section_candidates {σ ι : Type*} [Fintype σ]
    (I : Finset ι) (s : ι→ℤ) (b : ι→IntAffine σ) (U : IntAffine σ)
    (r x : σ→ℤ) (M k : ℤ) (hd : ∀ i∈I,s i≠0 → s i∣M) :
    let y := fun j => r j+M*x j
    (0≤k ∧ k≤U.eval y ∧ ∀ i∈I,0≤s i*k+(b i).eval y) ↔
      (∀ i∈lowerCandidates I s,(lowerGridCandidates s b r M i).eval x≤k) ∧
      (∀ i∈upperCandidates I s,k≤(upperGridCandidates s b U r M i).eval x) ∧
      ∀ g∈zeroGridGuards I s b r M,0≤g.eval x := by
  classical
  dsimp only
  constructor
  · rintro ⟨hk,hU,h⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi
      cases i with
      | none => simpa [lowerGridCandidates] using hk
      | some i =>
        obtain ⟨hi,hp⟩ := (some_mem_lowerCandidates I s i).mp hi
        have hfloor := affine_eval_residue_floor (b i) r x M (s i) (ne_of_gt hp) (hd i hi (ne_of_gt hp))
        simpa [lowerGridCandidates,IntAffine.eval_subOffset,←hfloor] using
          (affine_constraint_up (s i) ((b i).eval _) k hp).mp (h i hi)
    · intro i hi
      cases i with
      | none => simpa [upperGridCandidates,IntAffine.eval_grid] using hU
      | some i =>
        obtain ⟨hi,hn⟩ := (some_mem_upperCandidates I s i).mp hi
        have hfloor := affine_eval_residue_floor (b i) r x M (-s i) (by omega)
          (neg_dvd.mpr (hd i hi (ne_of_lt hn)))
        simpa [upperGridCandidates,←hfloor] using
          (affine_constraint_down (s i) ((b i).eval _) k hn).mp (h i hi)
    · intro g hg
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hi,hz⟩ := Finset.mem_filter.mp hi
      simpa [hz,IntAffine.eval_grid] using h i hi
  · rintro ⟨hlo,hup,hz⟩
    refine ⟨?_,?_,?_⟩
    · simpa [lowerGridCandidates] using hlo none (none_mem_lowerCandidates I s)
    · simpa [upperGridCandidates,IntAffine.eval_grid] using hup none (none_mem_upperCandidates I s)
    · intro i hi
      rcases lt_trichotomy (s i) 0 with hn | h0 | hp
      · have hfloor := affine_eval_residue_floor (b i) r x M (-s i) (by omega)
          (neg_dvd.mpr (hd i hi (ne_of_lt hn)))
        exact (affine_constraint_down (s i) ((b i).eval _) k hn).mpr (by
          simpa [upperGridCandidates,←hfloor] using hup (some i) (by simp [hi,hn]))
      · simpa [h0,IntAffine.eval_grid] using hz ((b i).grid r M) (by
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,h0⟩))
      · have hfloor := affine_eval_residue_floor (b i) r x M (s i) (ne_of_gt hp) (hd i hi (ne_of_gt hp))
        exact (affine_constraint_up (s i) ((b i).eval _) k hp).mpr (by
          simpa [lowerGridCandidates,IntAffine.eval_subOffset,←hfloor] using
            hlo (some i) (by simp [hi,hp]))

#print axioms affine_rounded_section_candidates
end KiwiLean.P3a
