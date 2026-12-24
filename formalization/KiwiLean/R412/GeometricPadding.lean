import KiwiLean.R412.PaddedSlots
import KiwiLean.R412.OrientedSeparator

/-!
# R412 §§6–7: separation for the explicit perturbation array

The geometric input at a nonauxiliary forbidden point is an oriented
long-edge separator with deterministic near-side score bounds, the
far-side forbidden test (or inactivity), and the prefix witness (8).
Every active noise is compared only to its own value at an auxiliary
vertex. This gives (12) simultaneously for every draw on the grid.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Perturbation.Cells

variable {X Ω : Type*} {V E J : Type} {m : ℕ}
    (C : Cells X Ω E) (T : SplitTree V E)

/-- On the near side b the original scores are small. Beyond the other
endpoint the perturbations are forbidden and the original scores zero,
unless the separator is inactive. The prefix witness is deterministic. -/
structure Separator (g e : E) (b : Bool) (x y u : X) (k A T₀ B : ℝ) : Prop where
  positive : 0 < T.cost e
  location : T.inSide e b g
  near : ∀ f, T.inSide e b f →
    T.directed (C.initial x) (T.endAt e b) f ≤ 2*A*k*T₀*pdist C.D x y
  value : T.directed (C.initial x) (T.endAt e b) e = A*B
  far : B = 0 ∨ ∀ f, T.inSide e (!b) f →
    x ∈ C.forbidden f ∧ T.directed (C.initial x) (T.endAt e (!b)) f = 0
  prefix_bound : pdist C.D x u ≤ max (2*k*T₀*pdist C.D x y) B

variable [Fintype X] [Fintype Ω] {L : ℝ}

theorem auxiliary_bound (hl : C.overlap L) (x u : X) (hu : ∀ f, u ∈ C.forbidden f)
    (σ : Ω → Fin m) (v : V) (f : E) :
    |T.directed (C.scores x σ) v f - T.directed (C.initial x) v f| ≤ L*pdist C.D x u := by
  have hh := C.score_lipschitz hl x u σ f
  rw [C.forbidden_zero (hu f),sub_self,sub_zero] at hh
  unfold SplitTree.directed
  split
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hh
  · exact hh

variable [Fintype E] [Fintype J] {o : V} {leaf : J → V} {g e : E} {b : Bool}
    {x y u : X} {A k T₀ B : ℝ}

theorem separator_distance (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hk' : 1 ≤ k) (hL : 0 ≤ L)
    (hT : 0 ≤ T₀) (hA : 0 < A) (ha : 2*(2*k+1)*L ≤ A)
    (hcell : C.overlap L) (hu : ∀ f, u ∈ C.forbidden f)
    (h : C.Separator T g e b x y u k A T₀ B)
    {σ : Ω → Fin m} {a c : J} {D : Set ℝ}
    (hx : T.assigned o leaf g a c (C.scores x σ) D) :
    pdist C.D x u ≤ 100*k^2*(1+T₀)*pdist C.D x y := by
  have hδ := pdist_nn C.D x y
  have hΔ := pdist_nn C.D x u
  have hk₀ : 0 ≤ k := by linarith
  apply absorb_forbidden hk' hL hT hδ hΔ hA ha h.prefix_bound
  rcases h.far with rfl|hf
  · rw [mul_zero]
    positivity
  obtain ⟨s,p,hp,hg,_⟩ := hx
  have hz : T.suppressed e (!b) (C.scores x σ) := by
    intro f h'
    obtain ⟨hy,hf'⟩ := hf f h'
    unfold SplitTree.directed
    rw [C.forbidden_zero hy]
    exact hf'
  have hn (f : E) (hh : T.inSide e b f) :
      T.directed (C.scores x σ) (T.endAt e b) f ≤
        2*A*k*T₀*pdist C.D x y + L*pdist C.D x u := by
    linarith [h.near f hh,(abs_le.mp (C.auxiliary_bound T hcell x u hu σ (T.endAt e b) f)).2]
  have hw := T.oriented_charge ho hl hk
    (M := 2*A*k*T₀*pdist C.D x y + L*pdist C.D x u) (by positivity)
    (p := p) ⟨a,c,s,hp⟩ h.positive h.location hg hz hn
  linarith [h.value,(abs_le.mp (C.auxiliary_bound T hcell x u hu σ (T.endAt e b) e)).1]

theorem separated_of_geometry (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hk' : 1 ≤ k) (hL : 0 ≤ L)
    (hT : 0 ≤ T₀) (hA : 0 < A) (ha : 2*(2*k+1)*L ≤ A)
    (hcell : C.overlap L) {aux : Finset X} (hu : ∀ u ∈ aux, ∀ f, u ∈ C.forbidden f)
    (a c : J) (h : ∀ x, (∃ σ D, T.assigned o leaf g a c (C.scores (m := m) x σ) D) →
      ∀ y ∈ C.forbidden g, y ∉ aux → ∃ u ∈ aux, ∃ e b B, C.Separator T g e b x y u k A T₀ B) :
    C.separated T o leaf g a c m aux (100*k^2*(1+T₀)) := by
  intro x σ D hx y hy
  by_cases hy' : y ∈ aux
  · refine ⟨y,hy',le_mul_of_one_le_left (pdist_nn _ _ _) ?_⟩
    nlinarith [mul_nonneg (sq_nonneg k) hT]
  obtain ⟨u,hu',_,_,_,hs⟩ := h x ⟨_,_,hx⟩ y hy hy'
  exact ⟨u,hu',C.separator_distance T ho hl hk hk' hL hT hA ha hcell (hu u hu') hs hx⟩

end KiwiLean.R412.Perturbation.Cells
