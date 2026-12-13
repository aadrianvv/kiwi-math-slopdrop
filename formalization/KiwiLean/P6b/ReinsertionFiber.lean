import KiwiLean.P6b.CheckedFibers
import KiwiLean.P6b.Reinsertion

/-! Feed the clique constraints into the mesh fiber estimate. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Classical Topology
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def FewOutside {W : Type} [DecidableEq W] (J : Finset I) (A : I → Finset W)
    (v : I → ℝ) (ε : ℝ) (Q : ℕ) (x : W → ℝ) : Prop :=
  ∃ i ∉ J, Box.Few (A i) (v i-ε) Q x

omit [Fintype I] [DecidableEq I] in
theorem fewOutside_down {W : Type} [DecidableEq W] (J : Finset I) (A : I → Finset W)
    (v : I → ℝ) (ε : ℝ) (Q : ℕ) : Box.Down (FewOutside J A v ε Q) := by
  intro x y hxy h
  obtain ⟨i,hi,hy⟩ := h
  exact ⟨i,hi,Box.few_down _ _ _ hxy hy⟩

def reinsertionCap (J : Finset I) (v : I → ℝ) (ε : ℝ) : ℝ :=
  (∑ i ∈ J, v i) + ((Fintype.card I - J.card : ℕ):ℝ)*ε

theorem linked_fiber_one (G : SimpleGraph V) (u : V) [Nonempty (Remaining u)]
    (c : Remaining u → I) (J : Finset I) (A : I → Finset (Remaining u))
    (hcol : ∀ i ∉ J, ∀ w ∈ A i, c w = i)
    (hlink : ∀ i ∉ J, ∀ w ∈ A i, G.Adj u w.val)
    (v : I → ℝ) (ε : ℝ) (Q : ℕ) (hv : ∑ i, v i = 1)
    (hc : 0 ≤ reinsertionCap J v ε)
    (hQ : Fintype.card I * editRadius (dropVertex G u) c ≤ Q) :
    gridVolume G ≤ Box.restrictedVolume (dropVertex G u) (FewOutside J A v ε Q) +
      gridVolume (dropVertex G u) * reinsertionCap J v ε := by
  apply fiber_one G u hc _ (fewOutside_down J A v ε Q)
  intro x hx _ hbad
  have H := reinsert_bound G (Function.Embedding.subtype (· ≠ u)) c J A {u} (by simp)
    hcol (fun i hi w hw n hn ↦ by
      have hh : n=u := mem_singleton.mp hn
      subst n
      exact hlink i hi w hw) x v ε hx hv Q hQ
    (fun i hi ↦ lt_of_not_ge (fun hh ↦ hbad ⟨i,hi,hh⟩))
  simpa only [reinsertionCap,Finset.sum_singleton] using H

theorem linked_fiber_two (G : SimpleGraph V) (u : V) (w : Remaining u)
    [Nonempty (RemainingTwo u w)] (edge : G.Adj u w.val)
    (c : RemainingTwo u w → I) (J : Finset I) (A : I → Finset (RemainingTwo u w))
    (hcol : ∀ i ∉ J, ∀ a ∈ A i, c a = i)
    (hlink₁ : ∀ i ∉ J, ∀ a ∈ A i, G.Adj u a.val.val)
    (hlink₂ : ∀ i ∉ J, ∀ a ∈ A i, G.Adj w.val a.val.val)
    (v : I → ℝ) (ε : ℝ) (Q : ℕ) (hv : ∑ i, v i = 1)
    (hc : 0 < reinsertionCap J v ε)
    (hQ : Fintype.card I * editRadius (dropVertex (dropVertex G u) w) c ≤ Q) :
    gridVolume G ≤ Box.restrictedVolume (dropVertex (dropVertex G u) w) (FewOutside J A v ε Q) / 2 +
      gridVolume (dropVertex (dropVertex G u) w) * ((reinsertionCap J v ε)^2/2) := by
  let e : RemainingTwo u w ↪ V :=
    (Function.Embedding.subtype (· ≠ w)).trans (Function.Embedding.subtype (· ≠ u))
  have hR : G.IsClique (({u,w.val} : Finset V) : Set V) := by
    simpa using (fun _ : u ≠ w.val ↦ edge)
  apply fiber_two G u w edge hc _ (fewOutside_down J A v ε Q)
  intro x hx _ hbad
  have H := reinsert_bound G e c J A {u,w.val} hR hcol
    (fun i hi a ha n hn ↦ by
      rcases mem_insert.mp hn with rfl | hn
      · exact hlink₁ i hi a ha
      · have he : n=w.val := mem_singleton.mp hn
        subst n
        exact hlink₂ i hi a ha) x v ε hx hv Q hQ
    (fun i hi ↦ lt_of_not_ge (fun hh ↦ hbad ⟨i,hi,hh⟩))
  have hdis : u ∉ ({w.val} : Finset V) := by simpa using w.property.symm
  simpa only [reinsertionCap,Finset.sum_insert hdis,Finset.sum_singleton] using H

#print axioms linked_fiber_one
#print axioms linked_fiber_two
end
end KiwiLean.P6b
