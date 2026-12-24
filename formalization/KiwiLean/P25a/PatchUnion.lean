import KiwiLean.P25a.CutCriteria
import KiwiLean.R418.ComponentPalette
import KiwiLean.R418.Compression

/-! R407 §4. A bounded family of patches with a common point can be
compressed over its actual exterior. The final patch may extend outside
the union, so one must retain the prescribed exterior points during
compression. The resulting bound is converted to arbitrary tuples. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {A X : Set α} {P : Set (Set α)} {S : Finset α}

theorem exterior_of_palettes
    (pal : ∀ n : ℕ, ∃ k : ℕ, ∃ c : PatchTuples X n → Fin k,
      ∀ x y, c x = c y ↔ ExteriorTupleTypeEq G X x.val y.val) :
    ExteriorFinite G X := by
  classical
  intro n
  by_cases fin : X.Finite
  · let : Finite X := fin
    exact Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  let : Infinite X := Set.infinite_coe_iff.mpr fin
  have pad (x : Fin n → X) : ∃ t : PatchTuples X n, ∃ d : Fin n → Fin n,
      ∀ i, t.val (d i) = (x i).val := by
    obtain ⟨U,sub,card⟩ := Infinite.exists_superset_card_eq (univ.image x) n
      (card_image_le.trans (by simp))
    let e := U.equivFinOfCardEq card
    let t := e.symm.toEmbedding.trans ((Function.Embedding.subtype (· ∈ U)).trans
      (Function.Embedding.subtype (· ∈ X)))
    let d (i : Fin n) := e ⟨x i,sub (mem_image_of_mem x (mem_univ i))⟩
    exact ⟨⟨t,fun i => (e.symm i).val.property⟩,d,fun i =>
      congrArg (fun r : U => r.val.val) (e.symm_apply_apply _)⟩
  choose t d eq using pad
  obtain ⟨_,c,hc⟩ := pal n
  apply finite_of_code _ (fun x => (c (t x),d x))
  rintro x y e _ ⟨D,hD,rfl⟩
  obtain ⟨same,addr⟩ := Prod.mk.inj e
  obtain ⟨g,hg,fg,mv⟩ := (hc _ _).mp same D hD
  refine ⟨g,⟨hg,fg⟩,?_⟩
  intro i
  rw [← eq x i,mv,addr,eq]

theorem exterior_of_bounds (bound : ∀ n, ∃ k, PatchBound G X n k) : ExteriorFinite G X := by
  apply exterior_of_palettes
  intro n
  obtain ⟨k,hk⟩ := bound n
  exact ⟨k,patch_palette hk⟩

def sweep (G : GroupOn α) (S : Finset α) (X : Set α) :=
  {z : α | ∃ g ∈ guard G S, ∃ x ∈ X, g x = z}

theorem subset_sweep : X ⊆ sweep G S X :=
  fun x hx => ⟨1,Subgroup.one_mem _,x,hx,rfl⟩

theorem stable_sweep : Stable (guard G S) (sweep G S X) := by
  rintro g hg _ ⟨f,hf,x,hx,rfl⟩
  exact ⟨g*f,Subgroup.mul_mem _ hg hf,x,hx,rfl⟩

theorem sweep_compression (mem : X ∈ P) {a : α} (ha : a ∈ X) (hs : a ∈ S)
    (inv : ∀ g ∈ G, ∀ T ∈ P, g '' T ∈ P)
    (transfer : ∀ U V, U ∈ P → V ∈ P → (U ∩ V).Nonempty →
      Transfers G U V ∨ Transfers G V U) :
    CompressesInto G P (sweep G S X) := by
  classical
  intro U D hU hD
  choose g hg x hx e using fun z : U => hU z z.property
  let F := insert X (univ.image (fun z : U => g z '' X))
  have fromGuard (T : Set α) (hT : T ∈ F) : ∃ f ∈ guard G S, T = f '' X := by
    rcases mem_insert.mp hT with rfl|h
    · exact ⟨1,Subgroup.one_mem _,by simp⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact ⟨_,hg z,rfl⟩
  have common (T : Set α) (hT : T ∈ F) : a ∈ T := by
    obtain ⟨f,hf,rfl⟩ := fromGuard T hT
    exact ⟨a,ha,hf.2 _ hs⟩
  have conn : PatchConnected F := fun T ht V hv =>
    Relation.ReflTransGen.single ⟨ht,hv,a,common T ht,common V hv⟩
  apply finite_connected_compression G P inv transfer F ⟨X,mem_insert_self ..⟩ conn _ U D
  · intro z hz
    let i : U := ⟨z,hz⟩
    exact ⟨g i '' X,mem_insert_of_mem
      (mem_image_of_mem (fun j : U => g j '' X) (mem_univ i)),x i,hx i,e i⟩
  · intro T ht d hd k
    obtain ⟨f,hf,rfl⟩ := fromGuard T ht
    exact hD d hd ⟨f,hf,k⟩
  · intro T ht
    obtain ⟨f,hf,rfl⟩ := fromGuard T ht
    exact inv f hf.1 X mem

theorem sweep_finite (mem : X ∈ P) {a : α} (ha : a ∈ X) (hs : a ∈ S)
    (inv : ∀ g ∈ G, ∀ T ∈ P, g '' T ∈ P)
    (transfer : ∀ U V, U ∈ P → V ∈ P → (U ∩ V).Nonempty →
      Transfers G U V ∨ Transfers G V U)
    (bound : ∀ n, ∃ k, ∀ T ∈ P, PatchBound G T n k) :
    ExteriorFinite G (sweep G S X) := by
  apply exterior_of_palettes
  intro n
  obtain ⟨k,hk⟩ := bound n
  exact ⟨k,labelled_component_palette (sweep_compression mem ha hs inv transfer) n k hk⟩

#print axioms sweep_finite
#print axioms exterior_of_bounds
end KiwiLean.P25a
