import KiwiLean.S0047.FinitePairGeometry

/-! Independent corners are indexed by the strict drops in row length.
Deleting any subset gives a horizontal strip on each side of the
transpose operation. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset YoungDiagram
noncomputable section

def rowDrops (v : List ℕ) := (range v.length).filter (fun i => readRow v (i+1) < readRow v i)

def rowEnd (α : YoungDiagram) (i : ℕ) := (i,α.rowLen i-1)

variable {α : YoungDiagram} {R : Finset ℕ}

lemma mem_drops {i : ℕ} : i ∈ rowDrops α.rowLens ↔ α.rowLen (i+1) < α.rowLen i := by
  simp only [rowDrops,mem_filter,mem_range,length_rowLens,readRow_rowLens]
  refine and_iff_right_of_imp ?_
  intro h
  exact mem_iff_lt_colLen.mp (show (i,0) ∈ α from mem_iff_lt_rowLen.mpr (by omega))

lemma row_end_inj (α : YoungDiagram) : Function.Injective (rowEnd α) :=
  fun _ _ e => congrArg Prod.fst e

lemma row_end_hit {i : ℕ} (h : i ∈ rowDrops α.rowLens) : rowEnd α i ∈ α := by
  rw [mem_drops] at h
  exact mem_iff_lt_rowLen.mpr (by omega)

lemma row_end_max {i : ℕ} (h : i ∈ rowDrops α.rowLens) {z : ℕ × ℕ}
    (hz : z ∈ α) (le : rowEnd α i ≤ z) : z = rowEnd α i := by
  rw [mem_drops] at h
  obtain ⟨a,b⟩ := z
  have I : i ≤ a := le.1
  have J : α.rowLen i-1 ≤ b := le.2
  have B := mem_iff_lt_rowLen.mp hz
  by_cases e : a = i
  · subst a
    exact Prod.ext rfl (le_antisymm (by change b ≤ α.rowLen i-1; omega) J)
  have := α.rowLen_anti (i+1) a (by omega)
  omega

lemma row_end_sub (h : R ⊆ rowDrops α.rowLens) : R.image (rowEnd α) ⊆ α.cells := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact row_end_hit (h hi)

def deleteEnds (h : R ⊆ rowDrops α.rowLens) : YoungDiagram where
  cells := α.cells \ R.image (rowEnd α)
  isLowerSet := by
    intro a b le hb
    obtain ⟨hit,miss⟩ := mem_sdiff.mp hb
    refine mem_sdiff.mpr ⟨α.isLowerSet le hit,?_⟩
    intro e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp e
    exact miss (mem_image.mpr ⟨i,hi,(row_end_max (h hi) hit le).symm⟩)

lemma delete_size (h : R ⊆ rowDrops α.rowLens) :
    (deleteEnds h).card = α.card - R.card := by
  change (α.cells \ R.image (rowEnd α)).card = α.cells.card - _
  rw [card_sdiff_of_subset (row_end_sub h),card_image_of_injective _ (row_end_inj α)]

lemma deleted_iff (h : R ⊆ rowDrops α.rowLens) (z : ℕ × ℕ) :
    (z ∈ α ∧ z ∉ deleteEnds h) ↔ z ∈ R.image (rowEnd α) := by
  change z ∈ α.cells ∧ z ∉ α.cells \ R.image (rowEnd α) ↔ _
  rw [mem_sdiff]
  exact ⟨fun ⟨hit,miss⟩ => by_contra (fun he => miss ⟨hit,he⟩),
    fun e => ⟨row_end_sub h e,fun t => t.2 e⟩⟩

lemma delete_inj {S : Finset ℕ} {h : R ⊆ rowDrops α.rowLens} {k : S ⊆ rowDrops α.rowLens}
    (eq : deleteEnds h = deleteEnds k) : R = S := by
  ext i
  have H := deleted_iff h (rowEnd α i)
  rw [eq,deleted_iff k] at H
  simpa [mem_image,(row_end_inj α).eq_iff] using H.symm

lemma delete_mono {S : Finset ℕ} {h : R ⊆ rowDrops α.rowLens} {k : S ⊆ rowDrops α.rowLens}
    (sub : R ⊆ S) : deleteEnds k ≤ deleteEnds h := by
  intro z hz
  obtain ⟨hit,miss⟩ := mem_sdiff.mp hz
  exact mem_sdiff.mpr ⟨hit,fun e => miss (image_mono _ sub e)⟩

lemma delete_horizontal (h : R ⊆ rowDrops α.rowLens) : α.InterlacedBy (deleteEnds h) := by
  rw [interlacedBy_iff,←geometric_interlace]
  refine ⟨fun _ hz => (mem_sdiff.mp hz).1,?_⟩
  intro u hu nu v hv nv eq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ((deleted_iff h u).mp ⟨hu,nu⟩)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ((deleted_iff h v).mp ⟨hv,nv⟩)
  rcases le_total i j with A|B
  · exact (row_end_max (h hi) hv ⟨A,eq.le⟩).symm
  exact row_end_max (h hj) hu ⟨B,eq.ge⟩

lemma delete_vertical (ha : α.transpose = α) (h : R ⊆ rowDrops α.rowLens) :
    α.InterlacedBy (deleteEnds h).transpose := by
  have swap (z : ℕ × ℕ) : z ∈ α ↔ z.swap ∈ α :=
    (show z ∈ α ↔ z ∈ α.transpose by rw [ha]).trans mem_transpose
  rw [interlacedBy_iff,←geometric_interlace]
  refine ⟨fun z hz => (swap z).mpr (mem_sdiff.mp (mem_transpose.mp hz)).1,?_⟩
  intro u hu nu v hv nv eq
  obtain ⟨i,_,I⟩ := mem_image.mp ((deleted_iff h u.swap).mp
    ⟨(swap u).mp hu,fun x => nu (mem_transpose.mpr x)⟩)
  obtain ⟨j,_,J⟩ := mem_image.mp ((deleted_iff h v.swap).mp
    ⟨(swap v).mp hv,fun x => nv (mem_transpose.mpr x)⟩)
  have A : i = j := (congrArg Prod.fst I).trans (eq.trans (congrArg Prod.fst J).symm)
  subst j
  exact Prod.swap_injective (I.symm.trans J)

#print axioms delete_horizontal
#print axioms delete_vertical
end
end KiwiLean.S0047.CriticalHook
