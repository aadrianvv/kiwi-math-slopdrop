import KiwiLean.P5e.TimeTree
import KiwiLean.P5e.ParentWindow
import KiwiLean.P5e.TileCharts

/-! Every non-sparse occupied time cell gives a spatially charged
point. The exceptional set is that of its own lineage. -/
namespace KiwiLean.P5e.Pieces.Calendar
open Finset Branching Spatial KiwiLean.P5d
open scoped Classical
noncomputable section

variable {E : Set ↥unitInterval} {r n j i d k : ℕ} {u : ℕ → Fin ((r^2)^2)}

theorem large_indices (h : j ∈ largeDepths (big r E) [] (trail u n)) :
    ∃ s : Finset ℕ, Real.sqrt ((r^2:ℕ):ℝ) ≤ s.card ∧
      ∀ a ∈ s, ∃ t ∈ E, Sample (r^2) a (lineageClock u t j) := by
  obtain ⟨hj,hb⟩ := mem_filter.mp h
  rw [trail_length,mem_range] at hj
  rw [mask_trail _ _ _ _ hj,big,decide_eq_true_eq] at hb
  refine ⟨(children (r^2) E (trail u j)).image Fin.val,?_,?_⟩
  · rw [card_image_of_injective _ Fin.val_injective,Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)]
    exact_mod_cast hb
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,hs⟩ := (mem_filter.mp hi).2
    exact ⟨t,ht,by rwa [time_trail] at hs⟩

theorem charged_of_not_sparse (A : VectorD d →L[ℝ] Plane)
    {w : WalkPath d} {f : ℝ → ℝ} {M δ ε : ℝ} {t : ↥unitInterval}
    {hn : 0 < (r^2)^2} (hr : 32 ≤ r) (rule : Rule δ ε (2^k) (r^2))
    (hM : 12*M ≤ 2^k) (hf : Graph A w E f)
    (ho : ∀ v, 10 * (exceptional A hn {g | badParent (r^2) ε (project A g)} M v w n).card ≤ n)
    (he : t ∈ E) (hi : i < ((r^2)^2)^n) (ht : t ∈ KiwiLean.P5d.cell (((r^2)^2)^n) i)
    (hs : i ∉ sparse r n E) :
    Tile.charged (abscissa A w '' E) f δ (r^2) k n (abscissa A w t) := by
  obtain ⟨v,hv,hv'⟩ := address_cell hn hi ht
  let D := exceptional A hn {g | badParent (r^2) ε (project A g)} M v w n
  have hp : 0 < r^2 := by
    have : 0 < r := by omega
    positivity
  have hq : (4:ℝ) ≤ ((r^2:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ r^2 by nlinarith)
  have hc : (trail v n) ∉ boundedPaths (children (r^2) E) (big r E)
      [] (trail v n).length ((trail v n).length/5) := by
    rw [trail_length]
    exact fun h ↦ hs (mem_image.mpr ⟨trail v n,h,hv⟩)
  have hg := many_regular_large [] (trail v n) D (follows_trail hp he hv')
    (by rw [trail_length]; exact ho v) hc
  rw [trail_length] at hg
  refine ⟨_,?_,hg,?_⟩
  · intro j hj
    have hh := (mem_filter.mp (mem_sdiff.mp hj).1).1
    rwa [trail_length] at hh
  intro j hj
  obtain ⟨hl,hd⟩ := mem_sdiff.mp hj
  have hjn := (mem_filter.mp hl).1
  rw [trail_length] at hjn
  obtain ⟨s,hsize,hsub⟩ := large_indices hl
  have hpass : ordinary A {g | badParent (r^2) ε (project A g)} M
      (node hn v w j) (v j) :=
    Classical.byContradiction fun H ↦ hd (mem_filter.mpr ⟨hjn,H⟩)
  exact ordinary_bad A rule hp hq hf hM hpass hsize hsub
    (clock_early hp hv' (mem_range.mp hjn).le)

#print axioms charged_of_not_sparse
end
end KiwiLean.P5e.Pieces.Calendar