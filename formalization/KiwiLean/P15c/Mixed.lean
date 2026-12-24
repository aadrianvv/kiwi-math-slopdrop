import KiwiLean.P15c.Condition
import KiwiLean.P15c.MixedComplex

/-! Mixed differences of conditioned discrepancy sums, §3. -/

namespace KiwiLean.P15c
open Finset Module Submodule
noncomputable section

variable {s q : ℕ} [NeZero q] {F V ι : Type} [Field F] [AddCommGroup V]
  [Module F V] [Fintype V]

/-- Pair the corners that differ only at the given coordinate. -/
private theorem cancel_coordinate (j : Fin s) (f : Finset (Fin s) → ℝ)
    (h : ∀ E, f E = f (insert j E)) :
    ∑ E ∈ univ.powerset, (-1 : ℝ)^E.card * f E = 0 := by
  rw [← insert_erase (mem_univ j), sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun E hE => ?_
  have hj : j ∉ E := notMem_mono (mem_powerset.mp hE) (notMem_erase _ _)
  rw [card_insert_of_notMem hj, pow_succ, ← h]
  ring

/-- Only the summands in `S` survive. Those summands are supported on the
empty corner, while every other summand is constant in some direction. -/
private theorem mixed_sum {X : Type} {S T : Finset X} (hST : S ⊆ T)
    (A : X → ℝ) (f : Finset (Fin s) → X → ℝ) {D : ℝ}
    (h : ∀ E, |∑ x ∈ T, f E x| ≤ D)
    (hS : ∀ x ∈ S, ∀ E, f E x = if E = ∅ then A x else 0)
    (hT : ∀ x ∈ T, x ∉ S → ∃ j, ∀ E, f E x = f (insert j E) x) :
    |∑ x ∈ S, A x| ≤ 2^s * D := by
  have e : ∑ x ∈ S, A x = ∑ E ∈ univ.powerset, (-1 : ℝ)^E.card * ∑ x ∈ T, f E x := by
    simp_rw [mul_sum]
    rw [sum_comm (s := univ.powerset)]
    classical
    apply sum_subset_zero_on_sdiff hST
    · intro x hx
      obtain ⟨j,hj⟩ := hT x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
      exact cancel_coordinate j (fun E => f E x) hj
    intro x hx
    simp [hS x hx]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hle (E : Finset (Fin s)) (_ : E ∈ univ.powerset) :
      |(-1 : ℝ)^E.card * ∑ x ∈ T, f E x| ≤ D := by
    simpa [abs_mul, abs_pow] using h E
  simpa [card_powerset, nsmul_eq_mul] using
    sum_le_card_nsmul (univ : Finset (Fin s)).powerset _ D hle

/-- The block forms indexed by the positions left unmarked. -/
def freeForms (c : Fin s → ℕ → Dual F V) (pos : ι → Fin s × ℕ) (M : Finset ι)
    (i : ↥((M : Set ι)ᶜ)) : Dual F V :=
  c (pos i).1 (pos i).2

/-- At most one marked position per coordinate is observed by a summand.
The span hypothesis gives equality of the two relevant conditional sums. -/
private theorem paired_sum
    {c : Fin s → ℕ → Dual F V} {pos : ι → Fin s × ℕ} {M : Finset ι}
    (hu : LinearIndependent F (freeForms c pos M))
    (hd : ∀ T : Finset ι, T ⊆ M → T.card ≤ s →
      Disjoint (span F (Set.range (freeForms c pos M)))
        (span F (Set.range fun i : T => c (pos i).1 (pos i).2)))
    (r : Fin s → ℕ) (hr : ∀ j, ∃ i, pos i = (j, r j))
    (a b : ↥((M : Set ι)ᶜ) → F)
    (hab : ∀ i : ↥((M : Set ι)ᶜ), (pos i).2 = r (pos i).1 → a i = b i)
    (f : (Fin s → F) → ℝ) :
    (∑ x ∈ fiber (freeForms c pos M) a, f (fun j => c j (r j) x)) =
    ∑ x ∈ fiber (freeForms c pos M) b, f (fun j => c j (r j) x) := by
  classical
  choose i hi using hr
  let T := (univ.image i) ∩ M
  have hs : T ⊆ M := inter_subset_right
  have ht : T.card ≤ s := (card_le_card inter_subset_left).trans
    (card_image_le.trans (by simp))
  refine conditional_sum_eq hu (hd T hs ht) a b _ ?_
  intro x y he hx hy
  congr 1
  funext j
  have e : c (pos (i j)).1 (pos (i j)).2 x = c (pos (i j)).1 (pos (i j)).2 y := by
    by_cases h : i j ∈ M
    · exact he ⟨i j, mem_inter.mpr ⟨mem_image_of_mem i (mem_univ j), h⟩⟩
    · let k : ↥((M : Set ι)ᶜ) := ⟨i j,h⟩
      have hkr : (pos k).2 = r (pos k).1 := by simp [k, hi]
      exact (hx k).trans ((hab k hkr).trans (hy k).symm)
  simpa [hi] using e

variable {c : Fin s → ℕ → Dual F V} {pos : ι → Fin s × ℕ} {M : Finset ι}
    {σ : (Fin s × ℕ) → F ≃ Fin q} {I G : Fin s → Finset ℕ}
    {Φ : (Fin s → ℕ) → (Fin s → Fin q) → ℝ} {A : (Fin s → ℕ) → ℝ}
    {D : ℝ}

/-- Equation (2). The unmarked assignments prescribe maximal digits on the
chosen subsets, except at coordinates in `E`, and zero everywhere else. -/
theorem mixed_subset_bound
    (hu : LinearIndependent F (freeForms c pos M))
    (hd : ∀ T : Finset ι, T ⊆ M → T.card ≤ s →
      Disjoint (span F (Set.range (freeForms c pos M)))
        (span F (Set.range fun i : T => c (pos i).1 (pos i).2)))
    (hI : ∀ j, ∀ r ∈ I j, ∃ i, pos i = (j, r))
    (hGI : ∀ j, G j ⊆ I j)
    (hG : ∀ j, ∀ r ∈ G j, ∃ i ∉ M, pos i = (j, r))
    (dmax : Fin q)
    (hzero : ∀ r, ∀ d : Fin s → Fin q, (∃ j, d j = 0) → Φ r d = 0)
    (hmax : ∀ r, Φ r (fun _ => dmax) = A r)
    (h : ∀ x : V, |∑ r ∈ Fintype.piFinset I,
      Φ r (fun j => σ (j, r j) (c j (r j) x))| ≤ D)
    (S : Fin s → Finset ℕ) (hS : ∀ j, S j ⊆ G j) :
    |∑ r ∈ Fintype.piFinset S, A r| ≤ 2^s * D := by
  let u := freeForms c pos M
  let d (E : Finset (Fin s)) (p : Fin s × ℕ) : Fin q :=
    if p.2 ∈ S p.1 ∧ p.1 ∉ E then dmax else 0
  let a (E : Finset (Fin s)) (i : ↥((M : Set ι)ᶜ)) := (σ (pos i)).symm (d E (pos i))
  let digits (r : Fin s → ℕ) (x : V) (j : Fin s) := σ (j, r j) (c j (r j) x)
  let f (E : Finset (Fin s)) (r : Fin s → ℕ) :=
    (∑ x ∈ fiber u (a E), Φ r (digits r x)) / (fiber u (a E)).card
  have hp (E : Finset (Fin s)) : 0 < ((fiber u (a E)).card : ℝ) :=
    Nat.cast_pos.mpr (fiber_pos hu _)
  have hsub : Fintype.piFinset S ⊆ Fintype.piFinset I :=
    fun _ hr => Fintype.mem_piFinset.mpr fun j =>
      hGI j (hS j (Fintype.mem_piFinset.mp hr j))
  refine mixed_sum hsub A f ?_ ?_ ?_
  · intro E
    unfold f
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, sum_comm, abs_div, abs_of_pos (hp E), div_le_iff₀ (hp E)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ D (fun x _ => h x)
  · intro r hr E
    have eq (x : V) (hx : x ∈ fiber u (a E)) (j : Fin s) :
        digits r x j = if j ∉ E then dmax else 0 := by
      have hj := Fintype.mem_piFinset.mp hr j
      obtain ⟨i,hi,hip⟩ := hG j _ (hS j hj)
      have e := mem_fiber.mp hx ⟨i, hi⟩
      change c (pos i).1 (pos i).2 x = (σ (pos i)).symm (d E (pos i)) at e
      rw [hip] at e
      unfold digits
      rw [e, Equiv.apply_symm_apply]
      simp [d, hj]
    unfold f
    by_cases hE : E = ∅
    · subst E
      have ht (x : V) (hx : x ∈ fiber u (a ∅)) : Φ r (digits r x) = A r := by
        have hdigit : digits r x = (fun _ => dmax) := by
          funext j
          simp [eq x hx j]
        rw [hdigit, hmax]
      rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (hp ∅).ne',
        ite_eq_left rfl]
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hE
    rw [ite_eq_right hE, sum_eq_zero, zero_div]
    intro x hx
    exact hzero r _ ⟨j, by simp [eq x hx j, hj]⟩
  · intro r hr hnot
    rw [Fintype.mem_piFinset] at hnot
    obtain ⟨j,hj⟩ := not_forall.mp hnot
    refine ⟨j, fun E => ?_⟩
    unfold f
    rw [fiber_card_eq hu (a E) (a (insert j E))]
    congr 1
    refine paired_sum hu hd r (fun l => hI l _ (Fintype.mem_piFinset.mp hr l)) _ _ ?_
      (fun z => Φ r (fun l => σ (l, r l) (z l)))
    intro i hi
    unfold a
    congr 1
    by_cases he : (pos i).1 = j
    · simp [d, hi, he, hj]
    · simp [d, he]

end
end KiwiLean.P15c
