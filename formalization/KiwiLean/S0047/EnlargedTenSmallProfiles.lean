import KiwiLean.S0047.EnlargedTenResidualSigned

/-! A depth-three failure at radius seven or eight has exactly nine
columns. The middle four columns have height eight. Only the two
leading columns and the last three may vary. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram

def Profile (r a b x y z : ℕ) : Prop :=
  b ≤ a ∧ a+b+8 ≤ 2*r+10 ∧ y ≤ x ∧ z ≤ y ∧ a+b+32+x+y+z = 55+2*r

instance (r a b x y z : ℕ) : Decidable (Profile r a b x y z) := by
  unfold Profile
  infer_instance

set_option maxHeartbeats 600000 in
theorem small_profile {r : ℕ} {μ : YoungDiagram} (ru : r ≤ 8) (area : μ.card = 55+2*r)
    (R : Residual μ r) :
    ∃ a b x y z, μ.transpose.rowLens = [a,b,8,8,8,8,x,y,z] ∧
      8 ≤ b ∧ a ≤ 10 ∧ 5 ≤ z ∧ x ≤ 8 ∧ Profile r a b x y z := by
  obtain ⟨_,_,_,⟨large,_⟩|⟨low,_,P,L,_⟩⟩ := R
  · omega
  have H := μ.colLen_anti 0 1 (by decide)
  have I := μ.colLen_anti 1 2 (by decide)
  have J := μ.colLen_anti 2 3 (by decide)
  have B : μ.colLen 2 = 8 := by omega
  have C : μ.colLen 3 = 8 := by omega
  have W : μ.rowLen 0 = 9 := by
    have Q := corner_equality μ 3
    rw [C] at Q
    have R₀ := μ.rowLen_anti 0 1 (by decide)
    have R₂ := μ.rowLen_anti 1 2 (by decide)
    have R₃ := μ.rowLen_anti 1 3 (by decide)
    have R₄ := μ.rowLen_anti 1 4 (by decide)
    have R₅ := μ.rowLen_anti 1 5 (by decide)
    have R₆ := μ.rowLen_anti 1 6 (by decide)
    have R₇ := μ.rowLen_anti 1 7 (by decide)
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,rowLen_transpose]
      at Q low
    omega
  have E : μ.transpose.rowLens = [μ.colLen 0,μ.colLen 1,8,8,μ.colLen 4,μ.colLen 5,
      μ.colLen 6,μ.colLen 7,μ.colLen 8] := by
    rw [←true_columns,W]
    change [μ.colLen 0,μ.colLen 1,μ.colLen 2,μ.colLen 3,μ.colLen 4,μ.colLen 5,
      μ.colLen 6,μ.colLen 7,μ.colLen 8] = _
    rw [B,C]
  have D := μ.transpose.sum_rowLens_eq_card
  rw [E,card_transpose,area] at D
  simp only [List.sum_cons,List.sum_nil] at D
  have A₄ := μ.colLen_anti 3 4 (by decide)
  have A₅ := μ.colLen_anti 4 5 (by decide)
  have A₆ := μ.colLen_anti 5 6 (by decide)
  have A₇ := μ.colLen_anti 6 7 (by decide)
  have A₈ := μ.colLen_anti 7 8 (by decide)
  rw [show μ.colLen 4 = 8 by omega,show μ.colLen 5 = 8 by omega] at E
  exact ⟨_,_,_,_,_,E,by omega,by omega,by omega,by omega,H,by omega,A₇,A₈,by omega⟩

#print axioms small_profile
end
end KiwiLean.S0047.TenWide
