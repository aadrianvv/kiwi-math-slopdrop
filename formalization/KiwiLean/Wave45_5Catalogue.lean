module

public import KiwiLean.Wave45_5Core
public import KiwiLean.Wave45_5Profiles
public import KiwiLean.Wave45_5Planar

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

/-! Exact graph families used in the finite triangulation catalogue replay. -/

@[expose] public section
namespace KiwiLean.Wave45_5

open SimpleGraph
open scoped Sym2

variable {V W : Type*}

def attachmentAdj (G : SimpleGraph V) (mixed : V → Fin 2 → Prop)
    (link : Bool) : (V ⊕ Fin 2) → (V ⊕ Fin 2) → Prop
  | .inl u, .inl v => G.Adj u v
  | .inl u, .inr i => mixed u i
  | .inr i, .inl u => mixed u i
  | .inr i, .inr j => link = true ∧ i ≠ j

def attachTwo (G : SimpleGraph V) (mixed : V → Fin 2 → Prop)
    (link : Bool) : SimpleGraph (V ⊕ Fin 2) where
  Adj := attachmentAdj G mixed link
  symm.symm := by
    rintro (u | i) (v | j) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1,h.2.symm⟩
  loopless.irrefl := by
    rintro (v | i) h
    · exact G.irrefl h
    · exact h.2 rfl

/-- Attach vertex 0 as a leaf at `a` and vertex 1 as a leaf at `b`.
The attachment vertices may coincide. -/
def addTwoLeaves (G : SimpleGraph V) (a b : V) : SimpleGraph (V ⊕ Fin 2) :=
  attachTwo G (fun v i => if i = 0 then v = a else v = b) false

/-- Append the path `a -- 0 -- 1`, where 0 and 1 are new vertices. -/
def addPendantPath (G : SimpleGraph V) (a : V) : SimpleGraph (V ⊕ Fin 2) :=
  attachTwo G (fun v i => i = 0 ∧ v = a) true

@[simp] theorem addTwoLeaves_inl_inl (G : SimpleGraph V) (a b x y : V) :
    (addTwoLeaves G a b).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem addTwoLeaves_inl_inr (G : SimpleGraph V) (a b x : V) (i : Fin 2) :
    (addTwoLeaves G a b).Adj (.inl x) (.inr i) ↔
      (if i = 0 then x = a else x = b) := Iff.rfl

@[simp] theorem addTwoLeaves_inr_inl (G : SimpleGraph V) (a b x : V) (i : Fin 2) :
    (addTwoLeaves G a b).Adj (.inr i) (.inl x) ↔
      (if i = 0 then x = a else x = b) := Iff.rfl

@[simp] theorem addTwoLeaves_inr_inr (G : SimpleGraph V) (a b : V) (i j : Fin 2) :
    ¬ (addTwoLeaves G a b).Adj (.inr i) (.inr j) := by
  change ¬ (false = true ∧ _)
  simp

@[simp] theorem addPendantPath_inl_inl (G : SimpleGraph V) (a x y : V) :
    (addPendantPath G a).Adj (.inl x) (.inl y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem addPendantPath_inl_inr (G : SimpleGraph V) (a x : V) (i : Fin 2) :
    (addPendantPath G a).Adj (.inl x) (.inr i) ↔ i = 0 ∧ x = a := Iff.rfl

@[simp] theorem addPendantPath_inr_inl (G : SimpleGraph V) (a x : V) (i : Fin 2) :
    (addPendantPath G a).Adj (.inr i) (.inl x) ↔ i = 0 ∧ x = a := Iff.rfl

@[simp] theorem addPendantPath_inr_inr (G : SimpleGraph V) (a : V) (i j : Fin 2) :
    (addPendantPath G a).Adj (.inr i) (.inr j) ↔ i ≠ j := by
  change (true = true ∧ _) ↔ _
  simp

/-- Relabel the old vertices of a two-leaf attachment. -/
def addTwoLeavesIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (a b : V) :
    addTwoLeaves G a b ≃g addTwoLeaves H (f a) (f b) where
  toEquiv := f.toEquiv.sumCongr (Equiv.refl _)
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · change H.Adj (f u) (f v) ↔ G.Adj u v
      exact f.map_rel_iff
    · change (if j=0 then f u=f a else f u=f b) ↔ (if j=0 then u=a else u=b)
      split <;> exact f.injective.eq_iff
    · change (if i=0 then f v=f a else f v=f b) ↔ (if i=0 then v=a else v=b)
      split <;> exact f.injective.eq_iff
    · rfl

/-- Relabel the old vertices of a pendant-path attachment. -/
def addPendantPathIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (a : V) :
    addPendantPath G a ≃g addPendantPath H (f a) where
  toEquiv := f.toEquiv.sumCongr (Equiv.refl _)
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · change H.Adj (f u) (f v) ↔ G.Adj u v
      exact f.map_rel_iff
    · change (j=0 ∧ f u=f a) ↔ (j=0 ∧ u=a)
      rw [f.injective.eq_iff]
    · change (i=0 ∧ f v=f a) ↔ (i=0 ∧ v=a)
      rw [f.injective.eq_iff]
    · rfl

/-- Reversing the order of the two attachment vertices just swaps the two new leaves. -/
def swapTwoLeavesIso (G : SimpleGraph V) (a b : V) :
    addTwoLeaves G a b ≃g addTwoLeaves G b a where
  toEquiv := (Equiv.refl V).sumCongr (Equiv.swap 0 1)
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · rfl
    · fin_cases j <;> simp
    · fin_cases i <;> simp
    · simp


instance addTwoLeaves_decidableAdj (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (a b : V) : DecidableRel (addTwoLeaves G a b).Adj := by
  rintro (u | i) (v | j)
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable (if j = 0 then u = a else u = b))
  · exact inferInstanceAs (Decidable (if i = 0 then v = a else v = b))
  · exact inferInstanceAs (Decidable (false = true ∧ i ≠ j))

instance addPendantPath_decidableAdj (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (a : V) : DecidableRel (addPendantPath G a).Adj := by
  rintro (u | i) (v | j)
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable (j = 0 ∧ u = a))
  · exact inferInstanceAs (Decidable (i = 0 ∧ v = a))
  · exact inferInstanceAs (Decidable (true = true ∧ i ≠ j))

/-- Specialty is invariant under relabeling of vertices. -/
theorem specialty_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    specialty G = specialty H := by
  classical
  unfold specialty
  rw [Finset.sum_subtype G.edgeFinset (fun _ => mem_edgeFinset),
    Finset.sum_subtype H.edgeFinset (fun _ => mem_edgeFinset)]
  apply Fintype.sum_equiv f.mapEdgeSet
  rintro ⟨e, _⟩
  change edgeWeight G e = edgeWeight H (Sym2.map f e)
  induction e using Sym2.ind with
  | _ x y =>
      simp [edgeWeight, f.degree_eq]

/-- The source edge bits in graph6 order, starting with the least significant
bit in the decoded mask. -/
def graph6Mask (bytes : List Char) : ℕ :=
  ((bytes.zipIdx).map fun (c,j) =>
    ((List.range 6).map fun k =>
      if (c.toNat-63).testBit (5-k) then 2^(6*j+k) else 0).sum).sum

/-- Decode one short-header graph6 row. Invalid lines contribute no row. -/
def graph6Row (line : String) : Option (ℕ × ℕ) :=
  match line.toList with
  | [] => none
  | header :: bytes =>
      let n := header.toNat-63
      if 5 ≤ n ∧ n ≤ 12 ∧ bytes.length = (n*(n-1)/2+5)/6 ∧
          bytes.all (fun c => decide (63 ≤ c.toNat ∧ c.toNat ≤ 126)) = true then
        some (n, graph6Mask bytes)
      else none

/-- The literal graph6 triangulation catalogue accompanying the proof. -/
def catalogueText : String := include_str
  "../../results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/checks/planar-triangulations-n5-n12.g6"

/-- All decoded masks at a given order. -/
def catalogueRows (n : ℕ) : List ℕ :=
  (catalogueText.splitOn "\n").filterMap fun line =>
    (graph6Row line).bind fun (k,code) => if k=n then some code else none

/-- Position of the edge between distinct vertices in graph6 bit order. -/
def graph6EdgeIndex (a b : ℕ) : ℕ :=
  max a b*(max a b-1)/2+min a b

/-- The labeled simple graph represented by one decoded bit mask. -/
def catalogueGraph (n code : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ code.testBit (graph6EdgeIndex x.val y.val) = true
  symm.symm x y h := by
    refine ⟨h.1.symm, ?_⟩
    simpa only [graph6EdgeIndex, max_comm y.val x.val, min_comm y.val x.val] using h.2
  loopless.irrefl _ h := h.1 rfl

instance catalogueGraph_decidableAdj (n code : ℕ) : DecidableRel (catalogueGraph n code).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ code.testBit (graph6EdgeIndex x.val y.val) = true))

/-- External completeness of the finite triangulation catalogue up to graph
isomorphism, at every order at which the certificate is used. -/
def TriangulationCatalogueComplete : Prop :=
  ∀ (U : Type) [Fintype U] (T : SimpleGraph U) [DecidableRel T.Adj],
    5 ≤ Fintype.card U → Fintype.card U ≤ 12 → HasStraightLineDrawing T →
    T.edgeFinset.card = 3*Fintype.card U-6 →
      ∃ code ∈ catalogueRows (Fintype.card U),
        Nonempty (T ≃g catalogueGraph (Fintype.card U) code)

/-- The exact integer assertions on the literal catalogue that are checked
by the finite replay. The ordered leaf pairs suffice because swapping the
new vertices gives an isomorphism. -/
structure CatalogueReplay : Prop where
  minimal_upper :
    ∀ n code, 5 ≤ n → n ≤ 12 → code ∈ catalogueRows n →
      ∀ D : Finset (Sym2 (Fin n)), D ⊆ (catalogueGraph n code).edgeFinset → D.card ≤ 2 →
        ∀ m, 10 ≤ m → m ≤ 29 →
          ((catalogueGraph n code).deleteEdges D).edgeFinset.card = m →
          specialty ((catalogueGraph n code).deleteEdges D) ≤ minimalAnswer m
  leaves23_upper :
    ∀ code ∈ catalogueRows 9, ∀ (a b : Fin 9), a ≤ b →
      specialty (addTwoLeaves (catalogueGraph 9 code) a b) ≤ 103
  leaves26_upper :
    ∀ code ∈ catalogueRows 10, ∀ (a b : Fin 10), a ≤ b →
      specialty (addTwoLeaves (catalogueGraph 10 code) a b) ≤ 122
  path29_upper :
    ∀ code ∈ catalogueRows 11, ∀ a : Fin 11,
      specialty (addPendantPath (catalogueGraph 11 code) a) ≤ 134

private theorem catalogueIso_of_saturated (hCover : TriangulationCatalogueComplete)
    {U : Type} [Fintype U] (T : SimpleGraph U) [DecidableRel T.Adj] {n : ℕ}
    (hOrder : Fintype.card U = n) (hn₁ : 5 ≤ n) (hn₂ : n ≤ 12)
    (hDraw : HasStraightLineDrawing T) (hSat : T.edgeFinset.card = 3*n-6) :
    ∃ code ∈ catalogueRows n, Nonempty (T ≃g catalogueGraph n code) := by
  have h := hCover U T (by omega : 5 ≤ Fintype.card U) (by omega : Fintype.card U ≤ 12)
    hDraw (by simpa only [hOrder] using hSat)
  obtain ⟨code,hcode,⟨f⟩⟩ := h
  refine ⟨code,by simpa only [hOrder] using hcode,?_⟩
  rw [← hOrder]
  exact ⟨f⟩

/-- Transport a spanning subgraph to the labeled catalogue representative.
The exact edge-count difference supplies at most two deleted edges. -/
theorem minimal_catalogue_upper_from_iso (hReplay : CatalogueReplay) {m code : ℕ}
    {U : Type} [Fintype U] {H T : SimpleGraph U} [DecidableRel H.Adj] [DecidableRel T.Adj]
    (f : T ≃g catalogueGraph (minimumOrder m) code) (hcode : code ∈ catalogueRows (minimumOrder m))
    (hmlo : 10 ≤ m) (hmhi : m ≤ 29) (hsub : H ≤ T)
    (hT : T.edgeFinset.card = 3*minimumOrder m-6) (hH : H.edgeFinset.card = m) :
    specialty H ≤ minimalAnswer m := by
  classical
  let C := catalogueGraph (minimumOrder m) code
  let H' := H.map f.toEquiv
  let g : H ≃g H' := SimpleGraph.Iso.map f.toEquiv H
  have hHC : H' ≤ C := by
    intro x y hxy
    obtain ⟨u,v,huv,rfl,rfl⟩ := (SimpleGraph.map_adj f.toEquiv.toEmbedding H x y).mp hxy
    exact f.map_rel_iff.mpr (hsub huv)
  let D := C.edgeFinset \ H'.edgeFinset
  have hDsub : D ⊆ C.edgeFinset := Finset.sdiff_subset
  have hDcard : D.card ≤ 2 := by
    have hC' : C.edgeFinset.card = 3*minimumOrder m-6 := f.card_edgeFinset_eq.symm.trans hT
    have hH' : H'.edgeFinset.card = m := g.card_edgeFinset_eq.symm.trans hH
    rw [Finset.card_sdiff_of_subset (edgeFinset_mono hHC), hC', hH']
    unfold minimumOrder
    omega
  have hDdel : C.deleteEdges (D : Set (Sym2 _)) = H' := by
    dsimp only [D]
    rw [Finset.coe_sdiff, coe_edgeFinset, coe_edgeFinset, deleteEdges_sdiff_eq_of_le hHC]
  have df : C.deleteEdges (D : Set (Sym2 _)) ≃g H' := by
    rw [hDdel]
  have hnlo : 5 ≤ minimumOrder m := by unfold minimumOrder; omega
  have hnhi : minimumOrder m ≤ 12 := by unfold minimumOrder; omega
  have hCount : (C.deleteEdges (D : Set (Sym2 _))).edgeFinset.card = m :=
    df.card_edgeFinset_eq.trans (g.card_edgeFinset_eq.symm.trans hH)
  calc
    specialty H = specialty H' := specialty_iso g
    _ = specialty (C.deleteEdges (D : Set (Sym2 _))) := (specialty_iso df).symm
    _ ≤ _ := hReplay.minimal_upper _ _ hnlo hnhi hcode D hDsub hDcard m hmlo hmhi hCount

/-- Coverage of an arbitrary minimum-order planar graph after adjoining its
same-vertex triangulation. -/
theorem minimal_catalogue_upper (hCover : TriangulationCatalogueComplete) (hReplay : CatalogueReplay)
    {m : ℕ} {U : Type} [Fintype U] {H T : SimpleGraph U} [DecidableRel H.Adj] [DecidableRel T.Adj]
    (hOrder : Fintype.card U = minimumOrder m) (hDraw : HasStraightLineDrawing T)
    (hmlo : 10 ≤ m) (hmhi : m ≤ 29) (hsub : H ≤ T)
    (hT : T.edgeFinset.card = 3*minimumOrder m-6) (hH : H.edgeFinset.card = m) :
    specialty H ≤ minimalAnswer m := by
  obtain ⟨code,hcode,⟨f⟩⟩ := catalogueIso_of_saturated hCover T hOrder
    (by unfold minimumOrder; omega) (by unfold minimumOrder; omega) hDraw hT
  exact minimal_catalogue_upper_from_iso hReplay f hcode hmlo hmhi hsub hT hH

private theorem twoLeaves_upper_from_iso {n bound code : ℕ} {U : Type}
    [Fintype U] [DecidableEq U] {T : SimpleGraph U} [DecidableRel T.Adj]
    (f : T ≃g catalogueGraph n code)
    (h : ∀ a b : Fin n, a ≤ b → specialty (addTwoLeaves (catalogueGraph n code) a b) ≤ bound)
    (a b : U) : specialty (addTwoLeaves T a b) ≤ bound := by
  rw [specialty_iso (addTwoLeavesIso f a b)]
  rcases le_total (f a) (f b) with hab | hba
  · exact h _ _ hab
  · rw [specialty_iso (swapTwoLeavesIso (catalogueGraph n code) (f a) (f b))]
    exact h _ _ hba

/-- Every two-leaf attachment of a saturated nine-vertex planar core is
covered, including when the two attachment vertices coincide. -/
theorem twoLeaves23_catalogue_upper (hCover : TriangulationCatalogueComplete) (hReplay : CatalogueReplay)
    {U : Type} [Fintype U] [DecidableEq U] (T : SimpleGraph U) [DecidableRel T.Adj]
    (hOrder : Fintype.card U = 9) (hDraw : HasStraightLineDrawing T)
    (hSat : T.edgeFinset.card = 21) (a b : U) :
    specialty (addTwoLeaves T a b) ≤ 103 := by
  obtain ⟨code,hcode,⟨f⟩⟩ := catalogueIso_of_saturated hCover T hOrder
    (by decide) (by decide) hDraw hSat
  exact twoLeaves_upper_from_iso f (hReplay.leaves23_upper code hcode) a b

/-- Every two-leaf attachment of a saturated ten-vertex planar core is covered. -/
theorem twoLeaves26_catalogue_upper (hCover : TriangulationCatalogueComplete) (hReplay : CatalogueReplay)
    {U : Type} [Fintype U] [DecidableEq U] (T : SimpleGraph U) [DecidableRel T.Adj]
    (hOrder : Fintype.card U = 10) (hDraw : HasStraightLineDrawing T)
    (hSat : T.edgeFinset.card = 24) (a b : U) :
    specialty (addTwoLeaves T a b) ≤ 122 := by
  obtain ⟨code,hcode,⟨f⟩⟩ := catalogueIso_of_saturated hCover T hOrder
    (by decide) (by decide) hDraw hSat
  exact twoLeaves_upper_from_iso f (hReplay.leaves26_upper code hcode) a b

/-- Every two-edge pendant path on a saturated eleven-vertex planar core
is covered by the 29-edge replay. -/
theorem pendant29_catalogue_upper (hCover : TriangulationCatalogueComplete) (hReplay : CatalogueReplay)
    {U : Type} [Fintype U] [DecidableEq U] (T : SimpleGraph U) [DecidableRel T.Adj]
    (hOrder : Fintype.card U = 11) (hDraw : HasStraightLineDrawing T)
    (hSat : T.edgeFinset.card = 27) (a : U) :
    specialty (addPendantPath T a) ≤ 134 := by
  obtain ⟨code,hcode,⟨f⟩⟩ := catalogueIso_of_saturated hCover T hOrder
    (by decide) (by decide) hDraw hSat
  rw [specialty_iso (addPendantPathIso f a)]
  exact hReplay.path29_upper code hcode (f a)

#print axioms specialty_iso
#print axioms minimal_catalogue_upper
#print axioms twoLeaves23_catalogue_upper
#print axioms twoLeaves26_catalogue_upper
#print axioms pendant29_catalogue_upper

end KiwiLean.Wave45_5
