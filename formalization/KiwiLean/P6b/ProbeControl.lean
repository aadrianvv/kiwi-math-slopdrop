import KiwiLean.P6b.SpreadRestore

/-! The error in the simultaneous-fiber estimate may be reduced after
the exceptional set is fixed. The chamber multiplier C is unchanged. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6b.Spread Finset Filter
open scoped Topology
noncomputable section

def Control (A W M : ℕ → ℝ) (C S : ℝ) :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, A j*M j ≤ C*W j*(S+ξ)

variable {A W M : ℕ → ℝ} {C S R D ρ : ℝ}

theorem Control.comp (h : Control A W M C S) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Control (A ∘ φ) (W ∘ φ) (M ∘ φ) C S :=
  fun ξ hξ ↦ hφ.eventually (h ξ hξ)

theorem Control.lower (h : Control A W M C S) (hC : 0 < C) (hS : 0 ≤ S)
    (hD : 0 < D) (hm : Tendsto M atTop (𝓝 D))
    (hρ : 0 < ρ) (ha : ∀ᶠ j in atTop, ρ ≤ A j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j in atTop, ε ≤ W j := by
  refine ⟨ρ*(D/2)/(C*(S+1)),by positivity,?_⟩
  filter_upwards [h 1 zero_lt_one,ha,hm.eventually_const_lt (half_lt_self hD)] with j hj hv hd
  apply (div_le_iff₀ (by positivity)).mpr
  exact ((mul_le_mul hv hd.le (by positivity) (hρ.le.trans hv)).trans hj).trans_eq (by ring)

theorem Control.upper (h : Control A W M C S) (hD : 0 < D)
    (hm : Tendsto M atTop (𝓝 D)) (hw : Tendsto W atTop (𝓝 R))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, A j ≤ C*(R*(S/D))+δ := by
  let f (ξ : ℝ) := C*R*(S+ξ)/D
  have hc : Continuous f := by unfold f; fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hp : ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < ξ := self_mem_nhdsWithin
  have hs : f 0 < C*(R*(S/D))+δ := by
    rw [show f 0 = C*(R*(S/D)) by unfold f; ring]
    exact lt_add_of_pos_right _ hδ
  obtain ⟨ξ,hξ,hξ'⟩ := (hp.and (ht.eventually_lt_const hs)).exists
  have hu := (((hw.const_mul C).mul_const (S+ξ)).div hm hD.ne').eventually_lt_const hξ'
  filter_upwards [hu,hm.eventually_const_lt hD,h ξ hξ] with j hj hmj hv
  exact ((le_div_iff₀ hmj).mpr hv).trans hj.le

theorem control_of_fibers {U B X Y : ℕ → ℝ}
    (hb : ∀ᶠ j in atTop, 0 < B j) (hx : ∀ᶠ j in atTop, 0 < X j)
    (hy : ∀ᶠ j in atTop, 0 < Y j)
    (h : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ j in atTop, U j ≤ C*X j*(S+ξ)) :
    Control (fun j ↦ U j/B j) (fun j ↦ Y j/B j) (fun j ↦ Y j/X j) C S := by
  intro ξ hξ
  filter_upwards [hb,hx,hy,h ξ hξ] with j hb' hx' hy' hj
  calc
    _ ≤ C*X j*(S+ξ)/B j*(Y j/X j) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj hb'.le) (by positivity)
    _ = _ := by field_simp

theorem productWeight_pos {I : Type} [Fintype I] (m : I → ℕ) (n : ℕ) :
    0 < productWeight m n := by
  unfold productWeight
  exact div_pos (prod_pos fun _ _ ↦ by positivity) (by positivity)

#print axioms Control.lower
#print axioms Control.upper
#print axioms control_of_fibers
end
end KiwiLean.P6b.Fibers
