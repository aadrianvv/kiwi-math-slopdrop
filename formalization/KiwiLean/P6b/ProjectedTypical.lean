import KiwiLean.P6b.JointTypical
import KiwiLean.P6b.InducedParts
import KiwiLean.P6b.ReinsertionFiber

/-! The inherited partition retains the rare-event estimate after one
or two deletions. The rate assumption remains on the original graph. -/
namespace KiwiLean.P6b.Box
open Finset KiwiLean.P6a Real
open scoped Classical
noncomputable section

private theorem scale_deletion (u : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ n w t : ℕ, B ≤ n → n = w + t → t ≤ 2 →
      (t:ℝ) / n ≤ δ/2 ∧
      (δ/2)^2 * (n:ℝ)^2 ≤ δ^2 * (w:ℝ)^2 ∧
      (w:ℝ)*(u-δ) ≤ (n:ℝ)*(u-δ/2) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(|u|+δ+1)/(δ/2))
  refine ⟨K+4,?_⟩
  intro n w t hn he ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have he' : (n:ℝ) = (w:ℝ) + t := by exact_mod_cast he
  have ht' : (t:ℝ) ≤ 2 := by exact_mod_cast ht
  have hlarge : 2*(|u|+δ+1) ≤ (w:ℝ)*(δ/2) :=
    (div_le_iff₀ (half_pos hd)).mp (hK.le.trans (Nat.cast_le.mpr (by omega)))
  refine ⟨(div_le_iff₀ hn').mpr ?_,?_,?_⟩
  · rw [he']
    linarith only [ht',hlarge,abs_nonneg u,hd,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) t)]
  · rw [← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hsmall : (n:ℝ) ≤ 2 * (w:ℝ) := by exact_mod_cast (show n ≤ 2*w by omega)
    linarith only [mul_le_mul_of_nonneg_left hsmall hd.le]
  · have hcost : (t:ℝ)*(-u+δ/2) ≤ 2*(|u|+δ+1) :=
      (mul_le_mul_of_nonneg_left (show -u+δ/2 ≤ |u|+δ+1 by linarith [neg_le_abs u])
        (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right ht' (by positivity))
    rw [he']
    linarith only [hcost,hlarge]

/-- At every projection of codimension at most two, simultaneously
for all large linked subsets of the inherited parts, the exceptional
base volume is at most ξ times the whole base volume. This is the
remainder in both linked fiber bounds. -/
theorem projected_typical {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {ε η ξ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ δ > 0, ∃ N : ℕ,
    ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph V) (c : V → I) (e : W ↪ V) (t : ℕ),
      N ≤ Fintype.card V → Fintype.card V = Fintype.card W + t → t ≤ 2 →
      (∀ j, |partMass c j - v j| ≤ δ) →
      (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card V:ℝ)^2 →
      exp ((Fintype.card V:ℝ) * ((∑ j, v j * log (v j)) - δ)) ≤ gridVolume G →
      gridVolume G ≤ gridVolume (G.comap e) →
      ∀ (J : Finset I) (A : I → Finset W),
        (∀ i ∉ J, ∀ x ∈ A i, (c ∘ e) x = i) →
        (∀ i ∉ J, η * Fintype.card W ≤ ((A i).card:ℝ)) →
        restrictedVolume (G.comap e) (FewOutside J A v ε
          (Fintype.card I * editRadius (G.comap e) (c ∘ e))) ≤ ξ * gridVolume (G.comap e) := by
  obtain ⟨μ,_,δ,hd,M,h⟩ := typical_relative hv hs hε hη hξ
  obtain ⟨B,hB⟩ := scale_deletion (∑ j, v j * log (v j)) hd
  refine ⟨δ/2,half_pos hd,max B (M+2),?_⟩
  intro V W _ _ _ _ _ G c e t hn he ht hm hedit hr hp J A hcol hsize
  obtain ⟨ha,hb,hc⟩ := hB _ _ _ (le_trans (le_max_left _ _) hn) he ht
  have hw : M ≤ Fintype.card W := by omega
  have hm' (i : I) : |partMass (c ∘ e) i - v i| ≤ δ :=
    (abs_sub_le _ (partMass c i) _).trans
      ((add_le_add ((induced_partMass e c t he i).trans ha) (hm i)).trans_eq (by ring))
  have hedit' : (mismatch (G.comap e).Adj (fun x y ↦ (c ∘ e) x ≠ (c ∘ e) y):ℝ) ≤
      δ^2 * (Fintype.card W:ℝ)^2 :=
    (Nat.cast_le.mpr (induced_mismatch_le G e c)).trans (hedit.trans hb)
  obtain ⟨hQ,hbad⟩ := h W (G.comap e) (c ∘ e) hw hm' hedit'
    ((Real.exp_le_exp.mpr hc).trans (hr.trans hp))
  have hout (Q : ℕ) : FewOutside J A v ε Q =
      (fun f ↦ ∃ i ∈ Jᶜ, Few (A i) (v i-ε) Q f) := by
    funext f
    simp [FewOutside]
  rw [hout]
  exact hbad Jᶜ A _ (fun i hi ↦ hcol i (mem_compl.mp hi))
    (fun i hi ↦ hsize i (mem_compl.mp hi)) hQ

#print axioms projected_typical
end
end KiwiLean.P6b.Box
