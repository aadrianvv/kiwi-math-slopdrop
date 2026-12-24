import KiwiLean.P6b.ProbeRelabel
import KiwiLean.P6b.CleanSelection

/-! Extract an arbitrary internal-edge probe. We do not need a large
matching: the simultaneous pair inequality tolerates arbitrary sharing
of endpoints, and we pad with good vertices to a fixed dimension. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers KiwiLean.P6b.Deletion Finset Filter
open scoped Classical Topology
noncomputable section

private theorem fixed_pattern {α : Type} [Fintype α] (f : ℕ → α) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∀ j, f (ψ j) = f (ψ 0) := by
  have hex : ∃ a : α, ∃ᶠ j in atTop, f j = a := by
    by_contra hb
    have hh : ∀ᶠ j in atTop, ∀ a : α, ¬ f j = a := by
      refine eventually_all.mpr fun a ↦ ?_
      by_contra hf
      exact hb ⟨a,hf⟩
    obtain ⟨j,hj⟩ := hh.exists
    exact hj (f j) rfl
  obtain ⟨a,ha⟩ := hex
  obtain ⟨ψ,hψ,hpψ⟩ := exists_seq_forall_of_frequently ha
  exact ⟨ψ,hψ,fun j ↦ (hpψ j).trans (hpψ 0).symm⟩

section Finite

variable {V I : Type} [Fintype V] {δ η : ℝ}

theorem good_nonadj (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I)
    (u : V) (hu : ProbeGood G c δ u) :
    partMass c (c u)-δ ≤ nonadjFrac G u := by
  have h := partMass_le_nonadj G c u {c u}
  rw [sum_singleton,sum_singleton] at h
  linarith only [h,hu.2]

theorem good_common [Nonempty V] (G : SimpleGraph V) (c : V → I)
    (u v : V) (hu : ProbeGood G c δ u) (hv : ProbeGood G c δ v)
    (i : I) (hi : c u ≠ i) (hi' : c v ≠ i) (hm : η+δ+δ ≤ partMass c i) :
    η * Fintype.card V ≤ ((pairNeighbors G c u v i).card:ℝ) := by
  have h : ((colorPart c i).card:ℝ) ≤ ((pairNeighbors G c u v i).card:ℝ) +
      (crossMiss G c u).card + (crossMiss G c v).card := by
    exact_mod_cast pair_neighbors_lower G c u v i hi hi'
  have hh : (η+δ+δ)*Fintype.card V ≤ ((colorPart c i).card:ℝ) :=
    (le_div_iff₀ (by positivity)).mp hm
  linarith only [h,hh,hu.1,hv.1]

end Finite

variable {V : ℕ → Type} [∀ j, Fintype (V j)] {I : Type} [Fintype I] {k : ℕ}

theorem fixed_edge_selection (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I)
    (A : ∀ j, Finset (V j))
    (hk : ∀ j, k ≤ ((insideGraph (G j) (c j)).induce (↑(A j) : Set (V j))).edgeFinset.card)
    (hn : ∀ j, 2*k ≤ (A j).card) :
    ∃ (ψ : ℕ → ℕ) (e : ∀ j, Fin (Fintype.card (V (ψ j))-2*k) ⊕ Fin (2*k) ≃ V (ψ j))
      (F : SimpleGraph (Fin (2*k))) (g : Fin (2*k) → I),
      Tendsto ψ atTop atTop ∧ k ≤ F.edgeFinset.card ∧
      (∀ j u, returned (e j) u ∈ A (ψ j)) ∧
      (∀ j u, c (ψ j) (returned (e j) u) = g u) ∧
      ∀ j u v, F.Adj u v → g u = g v ∧
        (G (ψ j)).Adj (returned (e j) u) (returned (e j) v) := by
  choose e he using fun j ↦ endpoint_selection_in (insideGraph (G j) (c j)) (A j) (hk j) (hn j)
  let F (j : ℕ) := (insideGraph (G j) (c j)).comap (returned (e j))
  let g (j : ℕ) := c j ∘ returned (e j)
  obtain ⟨ψ,hψ,hp⟩ := fixed_pattern (fun j ↦ (F j,g j))
  have hF (j) : F (ψ j) = F (ψ 0) := congrArg Prod.fst (hp j)
  have hg (j) (u) : c (ψ j) (returned (e (ψ j)) u) = g (ψ 0) u :=
    congrFun (congrArg Prod.snd (hp j)) u
  refine ⟨ψ,fun j ↦ e (ψ j),F (ψ 0),g (ψ 0),hψ,(he (ψ 0)).2,
    fun j ↦ (he (ψ j)).1,hg,?_⟩
  intro j u v huv
  rw [← hF j] at huv
  have h : (G (ψ j)).Adj (returned (e (ψ j)) u) (returned (e (ψ j)) v) ∧
      c (ψ j) (returned (e (ψ j)) u) = c (ψ j) (returned (e (ψ j)) v) := huv
  exact ⟨(hg j u).symm.trans (h.2.trans (hg j v)),h.1⟩

#print axioms good_nonadj
#print axioms good_common
#print axioms fixed_edge_selection
end
end KiwiLean.P6b.Spread
