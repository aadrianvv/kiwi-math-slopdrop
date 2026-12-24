import KiwiLean.P6b.BoxMesh
import KiwiLean.P6b.BadBox

/-! Upper estimate for the actual volume of the low-occupancy event.
A short record and a short set of high vertices suffice to cover it. -/
namespace KiwiLean.P6b.Box
open Finset KiwiLean.P6a Real
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [Fintype I]

def budget (G : SimpleGraph V) (c : V → I) : ℕ :=
  editRadius G c + Fintype.card I * ((Fintype.card I-1)*editRadius G c)

variable [DecidableEq I] [DecidableEq V] [Nonempty V]

theorem few_cover (G : SimpleGraph V) (c : V → I)
    (hsize : ∀ i, Fintype.card I * editRadius G c < (colorPart c i).card)
    (A : Finset V) (h : ℝ) (Q : ℕ)
    (f : V → ℝ) (hf : Feasible G f) (hn : ∀ x, 0 ≤ f x) (hbad : Few A h Q f) :
    ∃ q ∈ thresholdRecords V I (budget G c) ×ˢ shortMasks V Q,
      ∀ x, f x ≤ trim c q.1 A q.2 h x := by
  obtain ⟨p,hp,hbox⟩ := record_cover G c hsize f hf hn
  let R := A.filter (fun x ↦ h ≤ f x)
  have hR : R ∈ shortMasks V Q :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hbad⟩
  refine ⟨(p,R),mem_product.mpr ⟨hp,hR⟩,?_⟩
  intro x
  have hx : f x ≤ side c p x := by
    unfold side
    split
    · simpa using hf {x} (by simp)
    · rename_i hnot
      rw [level,le_div_iff₀ (by positivity),mul_comm]
      exact hbox x hnot
  change f x ≤ trim c p A R h x
  unfold trim
  split
  · rename_i ha
    obtain ⟨ha',hr⟩ := mem_sdiff.mp ha
    exact le_min (le_of_not_ge (fun hh ↦ hr (mem_filter.mpr ⟨ha',hh⟩))) hx
  · exact hx

/-- All asymptotic losses are explicit: two record costs θ, the
rounding/mass loss τ(2-s), and the fixed gain from low occupancy. -/
theorem rare_high (G : SimpleGraph V) (c : V → I)
    (hsize : ∀ i, Fintype.card I * editRadius G c < (colorPart c i).card)
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {γ τ : ℝ} (ht : τ ≤ 1/2) (hγ : ∀ i, 2 * γ ≤ τ * v i)
    (hc : ∀ i, v i - γ ≤ partMass c i)
    (hL : (budget G c:ℝ) ≤ γ * Fintype.card V)
    (hk : (Fintype.card I:ℝ) ≤ τ * Fintype.card V)
    {i : I} {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ v i)
    {A : Finset V} (hA : ∀ x ∈ A, c x = i) (hA' : η * Fintype.card V ≤ (A.card:ℝ))
    {Q : ℕ} (hQ : (Q:ℝ) ≤ η * Fintype.card V / 2)
    {θ : ℝ} (hr : ((thresholdRecords V I (budget G c)).card:ℝ) ≤ exp ((Fintype.card V:ℝ)*θ))
    (hm : ((shortMasks V Q).card:ℝ) ≤ exp ((Fintype.card V:ℝ)*θ)) :
    restrictedVolume G (Few A (v i-ε) Q) ≤ exp ((Fintype.card V:ℝ) *
      ((∑ j, v j * log (v j)) + τ * (2 - ∑ j, v j * log (v j)) + 2*θ - gain ε η)) := by
  let s := thresholdRecords V I (budget G c) ×ˢ shortMasks V Q
  let a := fun q : Code V I × Finset V ↦ trim c q.1 A q.2 (v i-ε)
  let u := ∑ j, v j * log (v j)
  let C := exp ((Fintype.card V:ℝ) * (u + τ*(2-u) - gain ε η))
  have hvol : restrictedVolume G (Few A (v i-ε) Q) ≤ ∑ q ∈ s, ∏ x, a q x :=
    volume_of_cover G _ (few_down _ _ _) s a
      (fun q _ ↦ trim_nonneg c q.1 A q.2 (sub_nonneg.mpr hε')) (few_cover G c hsize _ _ _)
  have hbox (q) (hq : q ∈ s) : (∏ x, a q x) ≤ C := by
    obtain ⟨hp,hR⟩ := mem_product.mp hq
    have hrq : (q.2.card:ℝ) ≤ Q := Nat.cast_le.mpr (mem_filter.mp hR).2
    exact bad_box c hp hv hs ht hγ hc hL hk hε hε' hA hA' (hrq.trans hQ)
  have hcard : (s.card:ℝ) ≤ exp ((Fintype.card V:ℝ)*θ) * exp ((Fintype.card V:ℝ)*θ) := by
    dsimp only [s]
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hr hm (by positivity) (Real.exp_pos _).le
  refine hvol.trans ((sum_le_sum hbox).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (show 0 ≤ C from (Real.exp_pos _).le)).trans_eq ?_
  dsimp only [C,u]
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

#print axioms few_cover
#print axioms rare_high
end
end KiwiLean.P6b.Box
