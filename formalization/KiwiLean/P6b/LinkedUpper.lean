import KiwiLean.P6b.ProjectedTypical
import KiwiLean.P6b.CommonPart
import KiwiLean.P6b.DeleteFiber

/-! Uniform one- and two-vertex upper bounds with an arbitrarily small
relative error. All hypotheses now refer to the original graph and its
partition, with no projected-volume hypotheses. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a Real
open scoped Classical
noncomputable section

theorem remaining_card {V : Type} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card V = Fintype.card (Remaining u) + 1 := by
  have he : Fintype.card (Remaining u) = (univ.erase u).card := by
    change Fintype.card {v : V // v ≠ u} = _
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  rw [he,card_erase_add_one (mem_univ u),card_univ]

private theorem common_data {V W I : Type} [Fintype V] [Fintype W] [DecidableEq V]
    (G : SimpleGraph V) (e : W ↪ V) (c : V → I) (J : Finset I) (R : Finset V)
    (hr : ∀ y ∉ R, y ∈ Set.range e) {η : ℝ} (hη : 0 < η)
    (hsize : ∀ i ∉ J, η * Fintype.card V ≤ ((commonPart G c R i).card:ℝ)) :
    let A := fun i ↦ backset e (commonPart G c R i)
    (∀ i ∉ J, ∀ x ∈ A i, (c ∘ e) x = i) ∧
    (∀ i ∉ J, η * Fintype.card W ≤ ((A i).card:ℝ)) ∧
    (∀ i ∉ J, ∀ x ∈ A i, ∀ u ∈ R, G.Adj u (e x)) := by
  refine ⟨fun _ _ _ hx ↦ (mem_commonPart.mp (mem_backset.mp hx)).1,?_,
    fun _ _ _ hx ↦ (mem_commonPart.mp (mem_backset.mp hx)).2⟩
  intro i hi
  change η * Fintype.card W ≤ ((backset e (commonPart G c R i)).card:ℝ)
  rw [backset_common_card G e c R hr]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Fintype.card_le_of_injective e e.injective)) hη.le).trans (hsize i hi)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {v : I → ℝ} {ε η ξ : ℝ}

omit [DecidableEq I] in
theorem reinsertionCap_pos (J : Finset I) (hv : ∀ i, 0 < v i) (hε : 0 < ε) :
    0 < reinsertionCap J v ε := by
  unfold reinsertionCap
  by_cases hj : J.Nonempty
  · exact add_pos_of_pos_of_nonneg (sum_pos (fun i _ ↦ hv i) hj) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hj,sum_empty,card_empty,Nat.sub_zero,zero_add]
    positivity

/-- Both estimates hold for one common pair of tolerances δ,N. The
first tests ordinary neighborhoods; the second tests common
neighborhoods of an edge, yielding the triangular factor 1/2. -/
theorem linked_upper (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hε : 0 < ε) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ δ > 0, ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → I),
      N ≤ Fintype.card V → (∀ j, |partMass c j - v j| ≤ δ) →
      (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card V:ℝ)^2 →
      exp ((Fintype.card V:ℝ) * ((∑ j, v j * log (v j)) - δ)) ≤ gridVolume G →
      (∀ (u : V) [Nonempty (Remaining u)] (J : Finset I),
        (∀ i ∉ J, η * Fintype.card V ≤ ((neighborsFor G c u i).card:ℝ)) →
        gridVolume G ≤ gridVolume (dropVertex G u) * (reinsertionCap J v ε + ξ)) ∧
      (∀ (u : V) (w : Remaining u) [Nonempty (RemainingTwo u w)], G.Adj u w.val →
        ∀ J : Finset I, (∀ i ∉ J, η * Fintype.card V ≤ ((pairNeighbors G c u w.val i).card:ℝ)) →
        gridVolume G ≤ gridVolume (dropVertex (dropVertex G u) w) *
          ((reinsertionCap J v ε)^2 + ξ) / 2) := by
  obtain ⟨δ,hd,N,h⟩ := Box.projected_typical hv hs hε hη hξ
  refine ⟨δ,hd,N,?_⟩
  intro V _ _ G c hn hm hedit hr
  constructor
  · intro u _ J hsize
    let e : Remaining u ↪ V := Function.Embedding.subtype (· ≠ u)
    let A := fun i ↦ backset e (commonPart G c {u} i)
    have hsur : ∀ y ∉ ({u} : Finset V), y ∈ Set.range e := by
      intro y hy
      exact ⟨⟨y,by simpa using hy⟩,rfl⟩
    obtain ⟨hcol,hsz,hlink⟩ := common_data G e c J {u} hsur hη
      (by simpa only [commonPart_singleton] using hsize)
    have hbad := h V _ G c e 1 hn (remaining_card u) (by decide)
      hm hedit hr (gridVolume_dropVertex G u) J A hcol hsz
    have H := linked_fiber_one G u (c ∘ e) J A hcol
      (fun i hi x hx ↦ hlink i hi x hx u (mem_singleton_self _)) v ε _ hs
      (reinsertionCap_pos J hv hε).le le_rfl
    refine H.trans ((add_le_add hbad le_rfl).trans_eq ?_)
    change ξ * gridVolume (dropVertex G u) + gridVolume (dropVertex G u) * reinsertionCap J v ε = _
    ring
  · intro u w _ hedge J hsize
    let : Nonempty (Remaining u) := ⟨w⟩
    let e : RemainingTwo u w ↪ V :=
      (Function.Embedding.subtype (· ≠ w)).trans (Function.Embedding.subtype (· ≠ u))
    let R : Finset V := {u,w.val}
    let A := fun i ↦ backset e (commonPart G c R i)
    have hsur : ∀ y ∉ R, y ∈ Set.range e := by
      intro y hy
      simp only [R,mem_insert,mem_singleton,not_or] at hy
      exact ⟨⟨⟨y,hy.1⟩,fun h' ↦ hy.2 (congrArg Subtype.val h')⟩,rfl⟩
    obtain ⟨hcol,hsz,hlink⟩ := common_data G e c J R hsur hη
      (by simpa only [R,commonPart_pair] using hsize)
    have he : Fintype.card V = Fintype.card (RemainingTwo u w) + 2 := by
      rw [remaining_card u,remaining_card w]
    have hp := (gridVolume_dropVertex G u).trans (gridVolume_dropVertex (dropVertex G u) w)
    have hbad := h V _ G c e 2 hn he le_rfl hm hedit hr hp J A hcol hsz
    have H := linked_fiber_two G u w hedge (c ∘ e) J A hcol
      (fun i hi x hx ↦ hlink i hi x hx u (by simp [R]))
      (fun i hi x hx ↦ hlink i hi x hx w.val (by simp [R]))
      v ε _ hs (reinsertionCap_pos J hv hε) le_rfl
    refine H.trans ((add_le_add (div_le_div_of_nonneg_right hbad (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq ?_)
    change ξ * gridVolume (dropVertex (dropVertex G u) w) / 2 +
      gridVolume (dropVertex (dropVertex G u) w) * ((reinsertionCap J v ε)^2 / 2) = _
    ring

#print axioms linked_upper
end
end KiwiLean.P6b
