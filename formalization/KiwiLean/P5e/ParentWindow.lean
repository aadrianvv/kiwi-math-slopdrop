import KiwiLean.P5e.NodeClock
import KiwiLean.P5e.TileLevel

/-! Regularity of a normalized node and many occupied children force
a bad tile. All horizontal coordinates in the statement before the
time change are coordinates of the original path. -/
namespace KiwiLean.P5e.Pieces
open Spatial KiwiLean.P5d Finset
noncomputable section

variable {R d j : ℕ} (A : VectorD d →L[ℝ] Plane)
  {w g : WalkPath d} {E : Set ↥unitInterval} {f : ℝ → ℝ}
  {δ ε M L : ℝ} {u : ℕ → Fin (R^2)} {hn : 0 < R^2}

def abscissa (w : WalkPath d) (t : ↥unitInterval) := (A (w t)).1
def Graph (w : WalkPath d) (E : Set ↥unitInterval) (f : ℝ → ℝ) :=
  Short f ∧ MonotoneOn (abscissa A w) E ∧ ∀ t ∈ E, (A (w t)).2 = f (abscissa A w t)

theorem Preserves.agree (hg : Preserves (u j) (node hn u w j) g)
    (hf : Graph A w E f) (b : Bool) :
    ∃ z, agrees E (abscissa A w) (fun t ↦ lineageClock u t j) f (project A g)
      R (u j).val b z ((R:ℝ)^j) := by
  obtain ⟨z,hz⟩ := normalized A hn u w j
  obtain ⟨p,q,hg⟩ := hg
  let c := if b then q else p
  refine ⟨z + A c,?_⟩
  intro t ht hs
  let v : ↥unitInterval := ⟨lineageClock u t j,hs.1,hs.2.1⟩
  have he : g v = node hn u w j v + c := by
    cases b
    · exact (hg v).1 hs.2.2
    · exact (hg v).2 hs.2.2
  have hx : project A g (lineageClock u t j) = (z + A c) + (R:ℝ)^j • A (w t) := by
    have hu := hz t v.property
    change project A (node hn u w j) (v:ℝ) = _ at hu
    change project A g (v:ℝ) = _
    rw [point_eq] at hu
    rw [point_eq,he,map_add,hu]
    abel
  change (project A g (lineageClock u t j)).1 = _ ∧
    (project A g (lineageClock u t j)).2 = _
  rw [hx,← hf.2.2 t ht]
  exact ⟨rfl,rfl⟩

theorem node_range (hm : mag A (node hn u w j) ≤ M)
    {t r : ↥unitInterval} (ht : lineageClock u t j ∈ Set.Icc (0:ℝ) 1)
    (hr : lineageClock u r j ∈ Set.Icc (0:ℝ) 1) :
    6*(R:ℝ)^j*|abscissa A w t - abscissa A w r| ≤ 12*M := by
  obtain ⟨z,hz⟩ := normalized A hn u w j
  have he (v : ↥unitInterval) (hv : lineageClock u v j ∈ Set.Icc (0:ℝ) 1) :
      |z.1+(R:ℝ)^j*abscissa A w v| ≤ M := by
    change |(z + (R:ℝ)^j • A (w v)).1| ≤ M
    rw [← hz v hv,← Real.norm_eq_abs]
    exact (norm_fst_le _).trans ((mag_point A _ _).trans hm)
  have hh := (abs_sub _ _).trans (add_le_add (he t ht) (he r hr))
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)^j)] at hh
  linarith only [hh]

theorem ordinary_bad (rule : Rule δ ε L R) (hR : 0 < R) (hlarge : 4 ≤ (R:ℝ))
    (hf : Graph A w E f) (hM : 12*M ≤ L)
    (h : ordinary A {g | badParent R ε (project A g)} M (node hn u w j) (u j))
    {s : Finset ℕ} (hs : Real.sqrt (R:ℝ) ≤ s.card)
    (hi : ∀ i ∈ s, ∃ t ∈ E, Sample R i (lineageClock u t j))
    {t : ↥unitInterval} (ht : lineageClock u t j ∈ Set.Icc (0:ℝ) 1)
    (I : Tile) (hm : I.margin (abscissa A w t)) (hL : (R:ℝ)^j*I.len = L) :
    I.Bad (abscissa A w '' E) f δ := by
  choose! q hq hq' using hi
  obtain ⟨hw,g,hg,hp⟩ := h
  refine rule.bad_level hR hlarge hf.2.1 (lineageClock_strict hn u j) hf.1 (by positivity)
    hs q (fun i hi' ↦ ?_) hg (hp.agree A hf) I hm hL
  exact ⟨hq i hi',hq' i hi',(node_range A hw ht ((hq' i hi').unit hR)).trans hM⟩

#print axioms ordinary_bad
end
end KiwiLean.P5e.Pieces