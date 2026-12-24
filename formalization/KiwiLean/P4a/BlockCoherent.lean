import KiwiLean.P4a.BlockShift

/-! Composition and compatible limits for a sequence of survival blocks. -/
namespace KiwiLean.P4a.BlockProduct

open Filter
open scoped Topology
noncomputable section

variable {S : Type*} [NormedRing S] [CompleteSpace S]

omit [CompleteSpace S] in
theorem product_split (F : ℕ → S) (r n : ℕ) :
    product F (r+n) = product F r * product (fun j => F (r+j)) n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [← Nat.add_assoc, product, product, ih, mul_assoc]

theorem projectedLimit_tendsto (A P : S) (E : ℕ → S) {M D C a b ρ : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (hr : ρ < 1) (haρ : a < ρ) (hbρ : b ≤ ρ)
    (hU : ∀ j, ‖product (fun k => A + E k) j‖ ≤ M)
    (hE : ∀ j : ℕ, ‖E j‖ ≤ D * a^j)
    (hA : ∀ j : ℕ, ‖A^j-P‖ ≤ C * b^j) :
    Tendsto (product (fun j => A + E j)) atTop (𝓝 (projectedLimit A P E)) := by
  obtain ⟨B, _, hB⟩ := exponential_limit A P E hM hD hC ha hb hρ hr haρ hbρ hU hE hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hu : Tendsto (fun n : ℕ => B * ρ^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hr).const_mul B
  exact squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
    (eventually_atTop.mpr ⟨1, fun n hn => hB n hn⟩) hu

omit [CompleteSpace S] in
theorem limit_coherent (A P : S) (E : ℕ → S) (r : ℕ)
    (h : Tendsto (product (fun j => A + E j)) atTop (𝓝 (projectedLimit A P E)))
    (hs : Tendsto (product (fun j => A + E (r+j))) atTop
      (𝓝 (projectedLimit A P (fun j => E (r+j))))) :
    projectedLimit A P E =
      product (fun j => A + E j) r * projectedLimit A P (fun j => E (r+j)) := by
  have ht : Tendsto (fun n => product (fun j => A + E j) (r+n)) atTop (𝓝 (projectedLimit A P E)) := by
    simpa only [Function.comp_def, Nat.add_comm r] using h.comp (tendsto_add_atTop_nat r)
  apply tendsto_nhds_unique ht
  exact (tendsto_const_nhds.mul hs).congr (fun n => (product_split (fun j => A + E j) r n).symm)

end
end KiwiLean.P4a.BlockProduct

#print axioms KiwiLean.P4a.BlockProduct.product_split
#print axioms KiwiLean.P4a.BlockProduct.projectedLimit_tendsto
#print axioms KiwiLean.P4a.BlockProduct.limit_coherent
