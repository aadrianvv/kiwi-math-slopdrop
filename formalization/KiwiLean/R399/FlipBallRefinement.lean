import KiwiLean.R399.RefinedWidth
import KiwiLean.R399.TransversalFlip

/-! R399 / Drabik et al., Lemma 5.3 and Corollary 5.4. Every
transverse representative that matters for refining a block belongs
to the next unavoidable flip ball. Its trace cost is at most 2^k. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V Q : Type*} [Fintype V]

noncomputable def unavoidableBall (row : V → V → Prop) (Qlabel : V → Q)
    (x : V) (r : ℕ) : Finset V :=
  univ.filter fun y => ∀ g, BlockFlip Qlabel g → y ∈ closedReach (flipNeighbors row g) x r

theorem mem_unavoidableBall {row : V → V → Prop} {Qlabel : V → Q} {x y : V} {r : ℕ} :
    y ∈ unavoidableBall row Qlabel x r ↔
      ∀ g, BlockFlip Qlabel g → y ∈ closedReach (flipNeighbors row g) x r := by
  simp [unavoidableBall]

theorem unavoidableBall_inc (row : V → V → Prop) (Qlabel : V → Q) (x : V) (r : ℕ) :
    unavoidableBall row Qlabel x r ⊆ unavoidableBall row Qlabel x (r+1) := by
  intro z hz
  exact mem_unavoidableBall.mpr (fun f hf =>
    closedReach_step _ _ _ (mem_unavoidableBall.mp hz f hf))

theorem refined_unavoidableBall_width (row : V → V → Prop)
    (P Qlabel : V → Q) (S : Finset V) (x : V) (r k : ℕ)
    (hfine : ∀ u v, P u = P v → Qlabel u = Qlabel v)
    (transversal : Set.InjOn P (S : Set V))
    (outer : ((unavoidableBall row Qlabel x (r+1)).image P).card ≤ k) :
    ((unavoidableBall row Qlabel x r).image (refined row P S)).card ≤ k*2^k := by
  classical
  let B := unavoidableBall row Qlabel x r
  let B' := unavoidableBall row Qlabel x (r+1)
  let parts := B.image P
  let source (p : Q) := B.filter fun y => P y = p
  let target (p : Q) := S.filter fun y => P y ≠ p
  let touched (p : Q) := mixedColumns row (source p) (target p)
  have old : parts.card ≤ k := (card_le_card (image_subset_image
    (unavoidableBall_inc row Qlabel x r))).trans outer
  have mixed (p : Q) : touched p ⊆ S ∩ B' := by
    intro w hw
    obtain ⟨ht,a,ha,b,hb,hneq⟩ := mem_filter.mp hw
    obtain ⟨hwS,hwP⟩ := mem_filter.mp ht
    obtain ⟨haB,haP⟩ := mem_filter.mp ha
    obtain ⟨hbB,hbP⟩ := mem_filter.mp hb
    refine mem_inter.mpr ⟨hwS,mem_unavoidableBall.mpr ?_⟩
    intro g hg
    have hg' := hg.2 a w b w (hfine a b (haP.trans hbP.symm)) rfl
    have neA : a ≠ w := fun e => hwP (e ▸ haP)
    have neB : b ≠ w := fun e => hwP (e ▸ hbP)
    by_cases h : row a w = g a w
    · have h' : row b w ≠ g b w := fun e => hneq (h.trans (hg'.trans e.symm))
      refine mem_biUnion.mpr ⟨b,mem_unavoidableBall.mp hbB g hg,?_⟩
      exact mem_insert_of_mem (mem_flipNeighbors.mpr ⟨neB,h'⟩)
    · refine mem_biUnion.mpr ⟨a,mem_unavoidableBall.mp haB g hg,?_⟩
      exact mem_insert_of_mem (mem_flipNeighbors.mpr ⟨neA,h⟩)
  have cardSB : (S ∩ B').card ≤ k := by
    have inj : Set.InjOn P (↑(S ∩ B') : Set V) :=
      transversal.mono (by intro y hy; exact (mem_inter.mp hy).1)
    rw [← card_image_of_injOn inj]
    exact (card_le_card (image_subset_image inter_subset_right)).trans outer
  let F (p : Q) := (source p).image (refined row P S)
  have per (p : Q) : (F p).card ≤ 2^k := by
    have eq : F p = ((source p).image (trace row (target p))).image (fun t => (p,t)) := by
      rw [image_image]
      apply image_congr
      intro y hy
      have hp := (mem_filter.mp hy).2
      simp only [refined,target,hp,Function.comp_apply]
    rw [eq]
    refine card_image_le.trans ?_
    exact (card_traces_le_pow_mixed row (source p) (target p)).trans
      (Nat.pow_le_pow_right (by decide) ((card_le_card (mixed p)).trans cardSB))
  have sub : (B.image (refined row P S)) ⊆ parts.biUnion F := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    exact mem_biUnion.mpr ⟨P v,mem_image.mpr ⟨v,hv,rfl⟩,
      mem_image.mpr ⟨v, mem_filter.mpr ⟨hv,rfl⟩,rfl⟩⟩
  exact ((card_le_card sub).trans
    (card_biUnion_le_card_mul parts F _ (fun p _ => per p))).trans
    (Nat.mul_le_mul_right _ old)

theorem refined_chosenBall_width (row : V → V → Prop)
    (P Qlabel : V → Q) (S : Finset V) (x : V) (r k : ℕ)
    (hfine : ∀ u v, P u = P v → Qlabel u = Qlabel v)
    (transversal : Set.InjOn P (S : Set V))
    (g : V → V → Prop) (hg : BlockFlip Qlabel g)
    (outer : ((closedReach (flipNeighbors row g) x (r+1)).image P).card ≤ k) :
    ((closedReach (flipNeighbors row g) x r).image (refined row P S)).card ≤ k*2^k := by
  classical
  let B := closedReach (flipNeighbors row g) x r
  let B' := closedReach (flipNeighbors row g) x (r+1)
  let parts := B.image P
  let source (p : Q) := B.filter fun y => P y = p
  let target (p : Q) := S.filter fun y => P y ≠ p
  let touched (p : Q) := mixedColumns row (source p) (target p)
  have old : parts.card ≤ k := (card_le_card (image_subset_image
    (closedReach_step (flipNeighbors row g) x r))).trans outer
  have mixed (p : Q) : touched p ⊆ S ∩ B' := by
    intro w hw
    obtain ⟨ht,a,ha,b,hb,hneq⟩ := mem_filter.mp hw
    obtain ⟨hwS,hwP⟩ := mem_filter.mp ht
    obtain ⟨haB,haP⟩ := mem_filter.mp ha
    obtain ⟨hbB,hbP⟩ := mem_filter.mp hb
    refine mem_inter.mpr ⟨hwS,?_⟩
    have hg' := hg.2 a w b w (hfine a b (haP.trans hbP.symm)) rfl
    have neA : a ≠ w := fun e => hwP (e ▸ haP)
    have neB : b ≠ w := fun e => hwP (e ▸ hbP)
    by_cases h : row a w = g a w
    · have h' : row b w ≠ g b w := fun e => hneq (h.trans (hg'.trans e.symm))
      refine mem_biUnion.mpr ⟨b,hbB,?_⟩
      exact mem_insert_of_mem (mem_flipNeighbors.mpr ⟨neB,h'⟩)
    · refine mem_biUnion.mpr ⟨a,haB,?_⟩
      exact mem_insert_of_mem (mem_flipNeighbors.mpr ⟨neA,h⟩)
  have cardSB : (S ∩ B').card ≤ k := by
    have inj : Set.InjOn P (↑(S ∩ B') : Set V) :=
      transversal.mono (by intro y hy; exact (mem_inter.mp hy).1)
    rw [← card_image_of_injOn inj]
    exact (card_le_card (image_subset_image inter_subset_right)).trans outer
  let F (p : Q) := (source p).image (refined row P S)
  have per (p : Q) : (F p).card ≤ 2^k := by
    have eq : F p = ((source p).image (trace row (target p))).image (fun t => (p,t)) := by
      rw [image_image]
      apply image_congr
      intro y hy
      have hp := (mem_filter.mp hy).2
      simp only [refined,target,hp,Function.comp_apply]
    rw [eq]
    refine card_image_le.trans ?_
    exact (card_traces_le_pow_mixed row (source p) (target p)).trans
      (Nat.pow_le_pow_right (by decide) ((card_le_card (mixed p)).trans cardSB))
  have sub : (B.image (refined row P S)) ⊆ parts.biUnion F := by
    intro c hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    exact mem_biUnion.mpr ⟨P v,mem_image.mpr ⟨v,hv,rfl⟩,
      mem_image.mpr ⟨v, mem_filter.mpr ⟨hv,rfl⟩,rfl⟩⟩
  exact ((card_le_card sub).trans
    (card_biUnion_le_card_mul parts F _ (fun p _ => per p))).trans
    (Nat.mul_le_mul_right _ old)

#print axioms refined_unavoidableBall_width
#print axioms refined_chosenBall_width

end KiwiLean.R399
