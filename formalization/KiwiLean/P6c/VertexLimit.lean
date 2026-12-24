import KiwiLean.P6c.VertexGaps
import KiwiLean.P6c.GlobalEndpoint

noncomputable section
namespace KiwiLean.P6c.Global
open Finset Filter Topology

/-- Only the initial run contributes nonunit factors. -/
theorem prefix_run_prod {n : ℕ} (a : Fin n → Bool) (q : ℝ) :
    (∏ t : Fin n, if (∀ i ≤ t, a i = true) then q else 1) =
      q ^ initialRun (List.ofFn a) := by
  induction n with
  | zero => simp [initialRun]
  | succ n ih =>
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    cases h : a 0 with
    | false =>
      have bad (t : Fin (n+1)) : ¬ (∀ i ≤ t, a i = true) :=
        fun ht ↦ Bool.false_ne_true (h.symm.trans (ht 0 (Fin.zero_le t)))
      simp [bad, h, initialRun]
    | true =>
      have first : ∀ i ≤ (0 : Fin (n+1)), a i = true := by
        intro i hi
        rw [le_antisymm hi (Fin.zero_le i)]
        exact h
      rw [ite_eq_left first, initialRun, pow_succ', ← ih (fun i ↦ a i.succ)]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have H : (∀ j ≤ i.succ, a j = true) ↔ ∀ j ≤ i, a j.succ = true := by
        rw [Fin.forall_fin_succ]
        simp [h]
      simp only [H]

variable {r s : ℕ}

/-- A finite sector converges to the factor determined by its initial run. -/
theorem vertex_sector_tendsto
    (p : SigmaR r → Fin r → Fin r) (good : Fin r → Bool) (hs : 0 < s)
    (hp : ∀ σ t, good (p σ t) = true ↔ ∀ i ≤ t, good (σ i) = true)
    {δ : ℕ → ℝ} {D : ℝ} (hd : Tendsto δ atTop (𝓝 D)) (hD : D < 1)
    (σ : SigmaR r) :
    Tendsto (fun n : ℕ ↦ ∏ t : Fin r,
      (1 + ((t.val : ℝ)+1) / n - (if good (p σ t) then δ n / s else 0))⁻¹)
        atTop (𝓝 ((1 - D / (s:ℝ))⁻¹ ^ initialRun (pattern good σ))) := by
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hx : 0 < 1-D/(s:ℝ) :=
    sub_pos.mpr ((div_lt_one hsR).mpr (hD.trans_le (by exact_mod_cast (show 1 ≤ s by omega))))
  unfold pattern
  rw [← prefix_run_prod]
  apply tendsto_finsetProd
  intro t _
  have ht : Tendsto (fun n : ℕ ↦ (1:ℝ) + ((t.val : ℝ)+1) / n) atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat ((t.val : ℝ)+1))
  by_cases hg : good (p σ t) = true
  · simp only [ite_eq_left hg, ite_eq_left ((hp σ t).mp hg)]
    exact (ht.sub (hd.div_const (s:ℝ))).inv₀ hx.ne'
  · have hb := mt (hp σ t).mpr hg
    simp only [ite_eq_right hg, ite_eq_right hb, sub_zero]
    simpa only [inv_one] using ht.inv₀ one_ne_zero

/-- The normalized scaled sector sum has the uniform weak-composition limit.
No assumptions on the rate, sign or integrality of δ n are needed. -/
theorem vertex_tendsto
    (p : SigmaR r → Fin r → Fin r) (good : Fin r → Bool) (hs : 0 < s)
    (hcount : ∑ i, (if good i then 1 else 0 : ℕ) = s)
    (hp : ∀ σ t, good (p σ t) = true ↔ ∀ i ≤ t, good (σ i) = true)
    {δ : ℕ → ℝ} {D : ℝ} (hd : Tendsto δ atTop (𝓝 D)) (hD : D < 1) :
    Tendsto (fun n : ℕ ↦ score p n (fun i ↦ if good i then δ n / s else 0))
      atTop (𝓝 (vertexValue r s D)) := by
  unfold score vertexValue
  rw [← uniform_initial_run good hcount (fun t ↦ (1-D/(s:ℝ))⁻¹ ^ t)]
  exact (tendsto_finsetSum Finset.univ
    (fun σ _ ↦ vertex_sector_tendsto p good hs hp hd hD σ)).div_const (r.factorial : ℝ)

theorem tail_vertex_tendsto (j : Fin r) {δ : ℕ → ℝ} {D : ℝ}
    (hd : Tendsto δ atTop (𝓝 D)) (hD : D < 1) :
    Tendsto (fun n : ℕ ↦ score pick n (vertex (δ n) j)) atTop
      (𝓝 (vertexValue r (tailSize j) D)) :=
  vertex_tendsto pick (good j) (tailSize_pos j) (good_count j) (good_pick j) hd hD


/-- For rational limiting deficit the explicit endpoint comparison picks
one tail with a fixed positive margin over every other tail, eventually. -/
theorem endpoint_selection_gap (hr : 2 ≤ r) {δ : ℕ → ℝ} {D : ℚ}
    (hd : Tendsto δ atTop (𝓝 (D:ℝ))) (hD : 0 < D) (hD' : D < 1) :
    ∃ k : Fin r,
      ((tailSize k = 1 ∧ (1-(D:ℝ)/r)⁻¹ ^ r < 1 + (D:ℝ) / (r*(1-(D:ℝ)))) ∨
       (tailSize k = r ∧ 1 + (D:ℝ) / (r*(1-(D:ℝ))) < (1-(D:ℝ)/r)⁻¹ ^ r)) ∧
      ∃ g : ℝ, 0 < g ∧ Filter.Eventually (fun n : ℕ ↦ ∀ j, j ≠ k →
        score pick n (vertex (δ n) j) + g ≤ score pick n (vertex (δ n) k)) atTop := by
  have h₀ : (0:ℝ) < D := by exact_mod_cast hD
  have h₁ : (D:ℝ) < 1 := by exact_mod_cast hD'
  have ht := fun j : Fin r ↦ tail_vertex_tendsto j hd h₁
  rw [← vertexValue_one r (by omega) _ h₁, ← vertexValue_last r (D:ℝ)]
  rcases lt_or_gt_of_ne (vertexValue_ne r hr D hD hD') with h | h
  · let k : Fin r := ⟨0, by omega⟩
    have hk : tailSize k = r := by simp [k,tailSize]
    refine ⟨k, Or.inr ⟨hk, h⟩, eventual_gap (F := fun (n : ℕ) (j : Fin r) ↦ score pick n (vertex (δ n) j))
      (f := fun j ↦ vertexValue r (tailSize j) D) k ht ?_⟩
    intro j hj
    rw [hk]
    have hj0 : 0 < j.val := by
      by_contra! h0
      exact hj (Fin.ext (by change j.val = 0; omega))
    have hjr : tailSize j < r := by unfold tailSize; omega
    by_cases h1 : tailSize j = 1
    · rw [h1]; exact h
    · exact vertexValue_lt_last _ _ (by have := tailSize_pos j; omega) hjr _ h₀ h₁
  · let k : Fin r := ⟨r-1, by omega⟩
    have hk : tailSize k = 1 := by change r-(r-1) = 1; omega
    refine ⟨k, Or.inl ⟨hk, h⟩, eventual_gap (F := fun (n : ℕ) (j : Fin r) ↦ score pick n (vertex (δ n) j))
      (f := fun j ↦ vertexValue r (tailSize j) D) k ht ?_⟩
    intro j hj
    rw [hk]
    have hj2 : 2 ≤ tailSize j := by
      unfold tailSize
      by_contra! h2
      exact hj (Fin.ext (by change j.val = r-1; omega))
    by_cases he : tailSize j = r
    · rw [he]; exact h
    · have hlt : tailSize j < r := lt_of_le_of_ne (Nat.sub_le _ _) he
      exact (vertexValue_lt_last _ _ hj2 hlt _ h₀ h₁).trans h

#print axioms endpoint_selection_gap

#print axioms prefix_run_prod
#print axioms vertex_tendsto
#print axioms tail_vertex_tendsto

/-- The real deficit sequence extends the data on all admissible orders.
Here n is the leaf count, so the total order is n+r. -/
theorem affine_shortage_tendsto (r : ℕ) (a b : ℚ) :
    Tendsto (fun n : ℕ ↦ (r : ℝ) - ((a : ℝ) * ((n:ℝ) + r) + b) / n)
      atTop (𝓝 (((r : ℚ) - a : ℚ) : ℝ)) := by
  have H : Tendsto (fun n : ℕ ↦ ((r : ℝ) - a) - ((a:ℝ) * r + b) / n)
      atTop (𝓝 ((r:ℝ) - a)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := ((r:ℝ) - a))).sub
        (tendsto_const_div_atTop_nhds_zero_nat ((a:ℝ) * r + b))
  rw [Rat.cast_sub, Rat.cast_natCast]
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

#print axioms affine_shortage_tendsto

end KiwiLean.P6c.Global
end
