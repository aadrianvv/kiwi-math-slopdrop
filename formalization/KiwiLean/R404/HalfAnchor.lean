import KiwiLean.R404.HalfCap

/-! The price of a near-boundary mixed pair is controlled by the
price of a genuinely boundary-started mixed pair. An intervening
arm then forces disjointness of any two like-coloured prefixes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
open scoped Classical

variable {c : Site} {h H r : ℕ} {ω : Config}

theorem flip_le (E : Set Config) :
    (siteLaw critical).real (flipColors ⁻¹' E) ≤ (siteLaw critical).real E := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have e := Measure.le_map_apply (μ:=siteLaw critical) measurable_flipColors.aemeasurable E
  rwa [criticalLaw_map_flip] at e

theorem flip_involutive : Function.Involutive flipColors := by
  intro ν
  funext z
  simp [flipColors]

theorem anchored_price (wide : h < H) (size : H+2 ≤ r)
    (small : (siteLaw critical).real (reach c (h+1) H) ≤ 1/4) :
    (siteLaw critical).real (both c h r) ≤ 2*(siteLaw critical).real (both c (H+1) (r-1) true) := by
  let A := reach c h r
  let B := flipColors ⁻¹' A
  let C := reach c (h+1) H
  let E := disjointColorOccurrence A C ∩ B
  have sub : both c h r ⊆ both c (H+1) (r-1) true ∪ (E ∪ (flipColors ⁻¹' E)) := by
    rintro ν ⟨a,b⟩
    rcases spare_or_anchor wide size a b with high | loss
    case inr => exact .inr (.inl ⟨loss,b⟩)
    have aa : flipColors (flipColors ν) ∈ A := flip_involutive ν |>.symm ▸ a
    rcases spare_or_anchor wide size b aa with low | loss
    · rw [flip_involutive ν] at low
      exact .inl ⟨low,high⟩
    exact .inr (.inr ⟨loss,aa⟩)
  have read : ReadsColors (boxAround c r) C :=
    reach_reads.mono (fun _ hz => (show latticeDist c _ ≤ H from hz).trans (by omega))
  have loss : (siteLaw critical).real E ≤ (siteLaw critical).real (both c h r) * (1/4) :=
    (siteLaw_BK_decreasing critical (finite_boxAround c r) (A:=A) (B:=B) reach_reads
      (dark_reads reach_reads) read reach_inc (dark_dec reach_inc) reach_inc).trans
      (mul_le_mul_of_nonneg_left small measureReal_nonneg)
  have total := ((measureReal_mono (μ:=siteLaw critical) sub).trans
    (measureReal_union_le _ _)).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
      (add_le_add loss ((flip_le E).trans loss))))
  linarith only [total]

private theorem left_tail {a : Site} {U : Set Site} (x : ℤ)
    (low : a.2 = c.2) (bound : x ≤ a.1) (mem : a ∈ U)
    (along : ∀ i ∈ Icc x a.1, (i,c.2-1) ∈ U) :
    Walk U (x,c.2-1) a := by
  have row : Walk (Icc x a.1 ×ˢ ({c.2-1} : Set ℤ)) (x,c.2-1) (a.1,c.2-1) :=
    walk_integer_row (mem_singleton _) ⟨le_rfl,bound⟩ ⟨bound,le_rfl⟩
  have sub : (Icc x a.1 ×ˢ ({c.2-1} : Set ℤ) : Set Site) ⊆ U := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    change j = c.2-1 at hj
    subst j
    exact along _ hi
  exact (row.mono sub).tail (.inr (.inl ⟨rfl,by rw [low]; norm_num⟩)) mem

private theorem right_tail {a : Site} {U : Set Site} (x : ℤ)
    (low : a.2 = c.2) (bound : a.1 ≤ x) (mem : a ∈ U)
    (along : ∀ i ∈ Icc a.1 x, (i,c.2-1) ∈ U) :
    Walk U (x,c.2-1) a := by
  have row : Walk (Icc a.1 x ×ˢ ({c.2-1} : Set ℤ)) (x,c.2-1) (a.1,c.2-1) :=
    walk_integer_row (mem_singleton _) ⟨bound,le_rfl⟩ ⟨le_rfl,bound⟩
  have sub : (Icc a.1 x ×ˢ ({c.2-1} : Set ℤ) : Set Site) ⊆ U := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    change j = c.2-1 at hj
    subst j
    exact along _ hi
  exact (row.mono sub).tail (.inr (.inl ⟨rfl,by rw [low]; norm_num⟩)) mem

theorem intervening {l d a b : Site} (rp : 0 < r)
    (lo : l.2 = c.2) (hi : d.2 = c.2) (below : a.2 = c.2)
    (lt : l.1 < a.1) (gt : a.1 < d.1) (stop : latticeDist c b = r)
    (dark : Walk (openSites (flipColors ω) ∩ area c r) a b) :
    ¬Walk (openSites ω ∩ area c (r-1)) l d := by
  intro bridge
  let A := (openSites ω ∩ area c (r-1)) ∪
    {z ∈ apron c r | z.2 = c.2-1 ∧ z.1 ≠ a.1}
  have inside : A ⊆ apron c r := by
    rintro z (h|h)
    · have low : c.2 ≤ z.2 := h.2.1
      have lim : latticeDist c z ≤ r-1 := h.2.2
      rw [apron_iff]
      rw [dist_formula] at lim
      omega
    exact h.1
  have rim (z : Site) (hz : z ∈ A) (up : c.2 ≤ z.2) : latticeDist c z ≠ r := by
    rcases hz with h | h
    · have lim : latticeDist c z ≤ r-1 := h.2.2
      omega
    have := h.2.1
    omega
  have avoid (z : Site) (hz : z ∈ A) (hit : z ∈ openSites (flipColors ω) ∩ area c r) : False := by
    rcases hz with h | h
    · have op : ω z = true := h.1
      have no : (!ω z) = true := hit.1
      rw [op] at no
      contradiction
    have : c.2 ≤ z.2 := hit.2.1
    have := h.2.1
    omega
  have left := apron_iff.mp (inside (Or.inl bridge.1))
  have right := apron_iff.mp (inside (Or.inl (Walk.target_mem bridge)))
  have L : Walk A (c.1-r-1,c.2-1) l := by
    refine left_tail _ lo left.1 (.inl bridge.1) ?_
    rintro i ⟨il,iu⟩
    exact .inr ⟨apron_iff.mpr (by dsimp; omega),rfl,by dsimp; omega⟩
  have R : Walk A (c.1+r+1,c.2-1) d := by
    refine right_tail _ hi right.2.1 (.inl (Walk.target_mem bridge)) ?_
    rintro i ⟨il,iu⟩
    exact .inr ⟨apron_iff.mpr (by dsimp; omega),rfl,by dsimp; omega⟩
  obtain ⟨z,hz,eq,_,up⟩ := cap_hits inside rim avoid rfl rfl
    ((L.trans (bridge.mono subset_union_left)).trans R.symm) stop dark
  rcases hz with h | h
  · have low : c.2 ≤ z.2 := h.2.1
    exact avoid z (.inl h) ((Prod.ext eq (by omega : z.2 = a.2)).symm ▸ dark.1)
  exact h.2.2 eq

#print axioms anchored_price
#print axioms intervening
end KiwiLean.R404.Triangular.Shore
