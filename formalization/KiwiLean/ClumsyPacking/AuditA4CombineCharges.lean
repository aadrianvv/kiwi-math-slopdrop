import KiwiLean.ClumsyPacking.AuditA4TorusWeight

namespace KiwiLean.AuditA4
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] {k N : ℕ} [NeZero N]
variable (C : ι → Shape k) (F : Finset (ι×Torus N))

theorem defect_surplus (c : ι) (hN : 2<(N:ℤ)) (hBox : 2*((k:ℤ)-1)<(N:ℤ))
    (hPack : isPacking (fun i => reducedCells N (C i)) F)
    (hMax : ∀ i,maximalAt (fun i => reducedCells N (C i)) F i)
    (hDef : 0<shapeDeficit (N:=N) C c c) :
    weighted (placementWeight F) (fun _ => 1)≤
      torusSurplus C F c + weighted (placementWeight F) (fun i => shapeDeficit (N:=N) C i c) := by
  classical
  have H := self_deficit_witness (C c) hN hBox (by unfold shapeDeficit at hDef; rw [pow_two,pow_two,pow_two]; omega)
  obtain ⟨z,hz,hD⟩ := H
  let S := fun i => reducedCells N (C i)
  obtain ⟨⟨u₁,u₀⟩,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h₁,h₀⟩ := Finset.mem_product.mp hu
  have HS := fixedDisplacement_surplus S F hPack hMax c h₀ h₁
  let f (i : ι) : ℕ := if u₁-u₀∉diff (S i) (S i) then 1 else 0
  have HF : (∑ a∈F,f a.1)=(F.filter (fun a => u₁-u₀∉diff (S a.1) (S a.1))).card := by
    exact (Finset.card_filter ..).symm
  have HFS : weighted (placementWeight F) (fun i => f i)≤torusSurplus C F c := by
    rw [weighted_type_sum,HF,torusSurplus]
    exact div_le_div_of_nonneg_right (by exact_mod_cast HS) (by positivity)
  have HM := weighted_mono (placementWeight F) (fun i => by unfold placementWeight; positivity)
    (f:=fun _ => 1) (g:=fun i => (f i:ℝ)+shapeDeficit (N:=N) C i c) (by
      intro i
      by_cases h : u₁-u₀∈diff (S i) (S i)
      · have HD := hD (C i) h
        have HP : 1≤shapeDeficit (N:=N) C i c := by unfold shapeDeficit; omega
        have HR : (1:ℝ)≤shapeDeficit (N:=N) C i c := by exact_mod_cast HP
        exact HR.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
      · simp [f,h])
  rw [weighted_add] at HM
  linarith

theorem weighted_run_surplus (c : ι) (b : Bool) (r : Point) {ℓ : ℕ} (hN : 8*(k:ℤ)+4<(N:ℤ))
    (hℓ : ℓ≤k) (hRun : ∀ j≤ℓ, r+(j:ℤ) • dir b ∈ (C c).cells)
    (hMax : ∀ i,maximalAt (fun i => reducedCells N (C i)) F i) :
    weighted (placementWeight F) (fun _ => 1)*(ℓ:ℝ) -
        weighted (placementWeight F) (fun i => axisCount b (C i)) ≤ torusSurplus C F c := by
  have H := run_surplus C F hMax c b r hN hℓ hRun
  have HS : weighted (placementWeight F) (fun i => (ℓ-axisCount b (C i):ℕ)) ≤
      torusSurplus C F c := by
    rw [weighted_type_sum,torusSurplus]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
  have HM := weighted_mono (placementWeight F) (fun i => by unfold placementWeight; positivity)
    (f:=fun i => (ℓ:ℝ)-axisCount b (C i))
    (g:=fun i => (ℓ-axisCount b (C i):ℕ)) (by
      intro i
      have H : ℓ≤(ℓ-axisCount b (C i))+axisCount b (C i) := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast H))
  rw [weighted_sub,weighted_const] at HM
  exact HM.trans HS

#print axioms defect_surplus
#print axioms weighted_run_surplus
end
end KiwiLean.AuditA4
