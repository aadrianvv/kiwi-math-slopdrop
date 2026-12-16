import KiwiLean.R412.ForestWindow
import KiwiLean.R412.HostWitness

/-!
# R412: the forest labels supply the geometric base block

This assembles the actual anchor forests, their unit-window bound
and the host block of variables. In addition to (L2),(L4),(L6) it
gives both pointwise bounds on label-vertex weight in §4. The
directional coordinates and signed profiles are not in this block.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X J I Y U E P : Type*} [Fintype X] [Fintype I] [Nonempty I]
  [Fintype J] [Fintype U] [Fintype P] [MetricSpace Y]
  {G : SimpleGraph X} {o : J → X} {L : I → SimpleGraph X}
  {F : Interpolation G Y} {T : Host Y E} {b Δ W D : ℝ} {R N m : ℕ} {s : ℕ → ℝ}

theorem forest_label_bounds (L : I → SimpleGraph X) (hg : G.Connected)
    (A : AnchorClasses G o R D P) (hΔ : 1 ≤ Δ) (hd : 1 ≤ D)
    (hr : (R:ℝ) = 100*Δ*D) (hp : (Fintype.card P:ℝ) ≤ 4*b)
    (ha : ∀ x, ∃ j, G.dist (o j) x ≤ R) (x : X) :
    (∑ u ∈ (treeLabels G o L R).labels with labelVertex u = x,
      (treeLabels G o L R).mass u) ∈ Set.Icc (1:ℝ) (100*b*Δ) := by
  rw [label_mass]
  obtain ⟨j,hj⟩ := ha x
  have hc : (covering G o R x).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hs : covering G o R x ⊆ covering G o (3*R) x := by
    intro k hk
    have := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine ⟨?_,le_trans ?_ (A.overlap hg (zero_lt_one.trans_le hd) hΔ hr hp x)⟩
  · exact_mod_cast (show 1 ≤ (covering G o R x).card from card_pos.mpr hc)
  · exact_mod_cast card_le_card hs

theorem TreeList.host_block [MeasurableSpace Y] [BorelSpace Y] [Fintype E]
    (H : TreeList G L W) (hg : G.Connected) (A : AnchorClasses G o R D P)
    (V : Tracks F T D U)
    (hb : 1 ≤ b) (hΔ : 1 ≤ Δ) (hw : 1 ≤ W) (hd : 1 ≤ D)
    (hr : (R:ℝ) = 100*Δ*D) (hu : (Fintype.card U:ℝ) ≤ b)
    (hp : (Fintype.card P:ℝ) ≤ 4*b) (he : (Fintype.card E:ℝ) ≤ b)
    (hl : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D)
    (hs : ∀ h ≤ N, 1 ≤ s h) (ht : Antitone s)
    (hn : (Fintype.card X:ℝ)^2 ≤ s 0)
    (J' : CoreIndex X N ↪ Fin m) (outside : Fin m → ℝ) :
    let M := treeLabels G o L R
    let K := loadBudget b Δ W D
    ∃ w : Fin m → ℝ, (∀ u ∉ Set.range J', w u = outside u) ∧
      (coreCoordinates J').Witness w s F.send N ∧
      (coreCoordinates J').BaseRows w G M labelVertex N s K ∧
      ∀ x, (∑ i ∈ M.labels with labelVertex i = x, M.mass i) ≤ K := by
  have hv := H.window hg A V hb hΔ hw hd hr hu hp hl
  have hk : 0 < loadBudget b Δ W D := by
    unfold loadBudget
    positivity
  exact F.host_witness T he hb hk hv hs ht (H.anchor o R) (H.joined o R) hn J' outside

end KiwiLean.R412.Routing
