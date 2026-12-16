import KiwiLean.R404.TriangularCutFaces
import KiwiLean.R398.RSWCorner

/-! Finite triangular Hex interfaces on an arbitrary family of
actual triangular faces. The proof sums the mod-two incidence
of one bichromatic-edge component; colors on the two sides
project to actual nearest-neighbor walks. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function
open scoped Classical BigOperators
noncomputable section

abbrev HexFace := ℤ × ℤ × Bool

def hexFaceEdges (c : HexFace) : Finset CutEdge :=
  faceEdges c.1 c.2.1 c.2.2

def hexFaceSites (c : HexFace) : Finset Site :=
  faceSites c.1 c.2.1 c.2.2

def hexEdges (F : Finset HexFace) : Finset CutEdge := F.biUnion hexFaceEdges

def hexSites (F : Finset HexFace) : Set Site := ↑(F.biUnion hexFaceSites)

def hexParity (F : Finset HexFace) (e : CutEdge) : ZMod 2 :=
  ((F.filter (fun c => e ∈ hexFaceEdges c)).card : ℕ)

def hexStep (F : Finset HexFace) (A : Set Site) (e f : CutEdge) : Prop :=
  isCutEdge A e ∧ isCutEdge A f ∧ ∃ c ∈ F, e ∈ hexFaceEdges c ∧ f ∈ hexFaceEdges c

abbrev hexRelated (F : Finset HexFace) (A : Set Site) := ReflTransGen (hexStep F A)

def hexMark (F : Finset HexFace) (A : Set Site) (seed e : CutEdge) : ZMod 2 :=
  if hexRelated F A seed e then 1 else 0

private theorem cut_related {F : Finset HexFace} {A : Set Site} {seed e : CutEdge}
    (cut : isCutEdge A seed) (h : hexRelated F A seed e) : isCutEdge A e := by
  rcases h with _|⟨_,last⟩
  · exact cut
  · exact last.2.1

private theorem hexMark_zero_of_not_cut {F : Finset HexFace} {A : Set Site} {seed e : CutEdge}
    (cut : isCutEdge A seed) (notcut : ¬ isCutEdge A e) : hexMark F A seed e = 0 :=
  ite_eq_right (fun h => notcut (cut_related cut h))

private theorem hexMark_eq_of_cuts_in_face {F : Finset HexFace} {A : Set Site}
    {seed e f : CutEdge} {c : HexFace} (hc : c ∈ F)
    (he : isCutEdge A e) (hf : isCutEdge A f)
    (heF : e ∈ hexFaceEdges c) (hfF : f ∈ hexFaceEdges c) :
    hexMark F A seed e = hexMark F A seed f := by
  have h : hexRelated F A seed e ↔ hexRelated F A seed f :=
    ⟨fun h => h.tail ⟨he,hf,c,hc,heF,hfF⟩,fun h => h.tail ⟨hf,he,c,hc,hfF,heF⟩⟩
  simp only [hexMark,h]

private theorem hexMark_face_add {F : Finset HexFace} {A : Set Site} {seed : CutEdge}
    (hSeed : isCutEdge A seed) {c : HexFace} (hc : c ∈ F)
    {e f g : CutEdge} (heF : e ∈ hexFaceEdges c) (hfF : f ∈ hexFaceEdges c)
    (hgF : g ∈ hexFaceEdges c) (hab : cutEdgeEnd e = cutEdgeStart f)
    (hbc : cutEdgeEnd f = cutEdgeEnd g) (hac : cutEdgeStart e = cutEdgeStart g) :
    hexMark F A seed e + hexMark F A seed f = hexMark F A seed g := by
  let a := cutEdgeStart e
  let b := cutEdgeEnd e
  let c' := cutEdgeEnd f
  have heC : isCutEdge A e ↔ ¬ (a ∈ A ↔ b ∈ A) := isCutEdge_iff A e
  have hfC : isCutEdge A f ↔ ¬ (b ∈ A ↔ c' ∈ A) := by
    rw [isCutEdge_iff]
    change (¬ (cutEdgeStart f ∈ A ↔ c' ∈ A)) ↔ _
    rw [← hab]
  have hgC : isCutEdge A g ↔ ¬ (a ∈ A ↔ c' ∈ A) := by
    rw [isCutEdge_iff,← hac,← hbc]
  by_cases he : a ∈ A ↔ b ∈ A
  · have hE := hexMark_zero_of_not_cut (F := F) hSeed (fun h => (heC.mp h) he)
    by_cases hf : b ∈ A ↔ c' ∈ A
    · have hF := hexMark_zero_of_not_cut (F := F) hSeed (fun h => (hfC.mp h) hf)
      have hG := hexMark_zero_of_not_cut (F := F) hSeed (fun h => (hgC.mp h) (he.trans hf))
      rw [hE,hF,hG,zero_add]
    · have hg : ¬ (a ∈ A ↔ c' ∈ A) := fun h => hf (he.symm.trans h)
      rw [hE,zero_add,hexMark_eq_of_cuts_in_face hc (hfC.mpr hf) (hgC.mpr hg) hfF hgF]
  · by_cases hf : b ∈ A ↔ c' ∈ A
    · have hF := hexMark_zero_of_not_cut (F := F) hSeed (fun h => (hfC.mp h) hf)
      have hg : ¬ (a ∈ A ↔ c' ∈ A) := fun h => he (h.trans hf.symm)
      rw [hF,add_zero,hexMark_eq_of_cuts_in_face hc (heC.mpr he) (hgC.mpr hg) heF hgF]
    · have hg : a ∈ A ↔ c' ∈ A := by tauto
      have hG := hexMark_zero_of_not_cut (F := F) hSeed (fun h => (hgC.mp h) hg)
      rw [hG,hexMark_eq_of_cuts_in_face hc (heC.mpr he) (hfC.mpr hf) heF hfF,zmod2_add_self]

private theorem hexMark_sum_face {F : Finset HexFace} {A : Set Site} {seed : CutEdge}
    (cut : isCutEdge A seed) {c : HexFace} (hc : c ∈ F) :
    ∑ e ∈ hexFaceEdges c, hexMark F A seed e = 0 := by
  obtain ⟨i,j,z⟩ := c
  cases z
  · have H := hexMark_face_add cut hc
      (e := vEdge i j) (f := dEdge i j) (g := hEdge i j)
      (by simp [hexFaceEdges,faceEdges]) (by simp [hexFaceEdges,faceEdges])
      (by simp [hexFaceEdges,faceEdges]) rfl rfl rfl
    simp only [hexFaceEdges,faceEdges,Bool.false_eq_true,ite_false]
    rw [Finset.sum_insert (by simp [vEdge,dEdge,hEdge]),
      Finset.sum_insert (by simp [dEdge,hEdge]),Finset.sum_singleton,← add_assoc,H,zmod2_add_self]
  · have H := hexMark_face_add cut hc
      (e := dEdge i j) (f := vEdge (i+1) j) (g := hEdge i (j+1))
      (by simp [hexFaceEdges,faceEdges]) (by simp [hexFaceEdges,faceEdges])
      (by simp [hexFaceEdges,faceEdges]) rfl rfl rfl
    simp only [hexFaceEdges,faceEdges,ite_true]
    rw [Finset.sum_insert (by simp [dEdge,vEdge,hEdge]),
      Finset.sum_insert (by simp [vEdge,hEdge]),Finset.sum_singleton,← add_assoc,H,zmod2_add_self]

private theorem hexMark_parity_sum {F : Finset HexFace} {A : Set Site} {seed : CutEdge}
    (cut : isCutEdge A seed) :
    ∑ e ∈ hexEdges F, hexParity F e * hexMark F A seed e = 0 := by
  classical
  calc
    _ = ∑ e ∈ hexEdges F, ∑ c ∈ F, if e ∈ hexFaceEdges c then hexMark F A seed e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [hexParity,nsmul_eq_mul]
    _ = ∑ c ∈ F, ∑ e ∈ hexEdges F, if e ∈ hexFaceEdges c then hexMark F A seed e else 0 := Finset.sum_comm
    _ = ∑ c ∈ F, ∑ e ∈ hexFaceEdges c, hexMark F A seed e := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun he => ⟨Finset.mem_biUnion.mpr ⟨c,hc,he⟩,he⟩⟩
    _ = 0 := Finset.sum_eq_zero (fun c hc => hexMark_sum_face cut hc)

/-- Starting at a bichromatic boundary edge (odd incidence), the
same face interface reaches some other bichromatic boundary edge. -/
theorem hexInterface_other_boundary {F : Finset HexFace} {A : Set Site} {seed : CutEdge}
    (hs : seed ∈ hexEdges F) (odd : hexParity F seed = 1) (cut : isCutEdge A seed) :
    ∃ e ∈ hexEdges F, e ≠ seed ∧ hexParity F e = 1 ∧ isCutEdge A e ∧ hexRelated F A seed e := by
  by_contra hn
  have H := hexMark_parity_sum (F := F) cut
  have vanish (e : CutEdge) (he : e ∈ hexEdges F) (ne : e ≠ seed) :
      hexParity F e * hexMark F A seed e = 0 := by
    by_cases h : hexRelated F A seed e
    · have n1 : hexParity F e ≠ 1 := fun q => hn ⟨e,he,ne,q,cut_related cut h,h⟩
      have z (x : ZMod 2) : x = 0 ∨ x = 1 := by
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [(z _).resolve_right n1,zero_mul]
    · exact mul_eq_zero_of_right _ (ite_eq_right h)
  rw [Finset.sum_eq_single seed vanish (fun hh => False.elim (hh hs)),
    odd,hexMark,ite_eq_left ReflTransGen.refl,mul_one] at H
  exact one_ne_zero H

theorem isCutEdge_compl (A : Set Site) (e : CutEdge) : isCutEdge Aᶜ e ↔ isCutEdge A e := by
  simp only [isCutEdge,mem_compl_iff,not_not]
  tauto

theorem hexEdgeEndpoints_mem_sites {F : Finset HexFace} {e : CutEdge} (he : e ∈ hexEdges F) :
    cutEdgeStart e ∈ hexSites F ∧ cutEdgeEnd e ∈ hexSites F := by
  obtain ⟨c,hc,h⟩ := Finset.mem_biUnion.mp he
  have E := edgeEndpoints_mem_faceSites h
  exact ⟨Finset.mem_biUnion.mpr ⟨c,hc,E.1⟩,Finset.mem_biUnion.mpr ⟨c,hc,E.2⟩⟩

theorem hexOutsideWalk {F : Finset HexFace} {A : Set Site} {seed e : CutEdge}
    (hs : seed ∈ hexEdges F) (cut : isCutEdge A seed) (h : hexRelated F A seed e) :
    Walk (Aᶜ ∩ hexSites F) (cutOutside A seed) (cutOutside A e) := by
  have memSite {f : CutEdge} (hf : f ∈ hexEdges F) (hc : isCutEdge A f) :
      cutOutside A f ∈ Aᶜ ∩ hexSites F := by
    refine ⟨cutOutside_notMem A hc,?_⟩
    rcases cutOutside_mem_endpoints A f with hh|hh
    · exact hh.symm ▸ (hexEdgeEndpoints_mem_sites hf).1
    · exact hh.symm ▸ (hexEdgeEndpoints_mem_sites hf).2
  induction h with
  | refl => exact Walk.refl (memSite hs cut)
  | @tail a b _ step ih =>
    obtain ⟨c,hc,ha,hb⟩ := step.2.2
    have old : cutStep A a b := ⟨step.1,step.2.1,c.1,c.2.1,c.2.2,ha,hb⟩
    rcases cutStep_outside_adjacent_or_eq A old with he|adj
    · exact he ▸ ih
    · exact ih.tail adj (memSite (Finset.mem_biUnion.mpr ⟨c,hc,hb⟩) step.2.1)

theorem hexInsideWalk {F : Finset HexFace} {A : Set Site} {seed e : CutEdge}
    (hs : seed ∈ hexEdges F) (cut : isCutEdge A seed) (h : hexRelated F A seed e) :
    Walk (A ∩ hexSites F) (cutOutside Aᶜ seed) (cutOutside Aᶜ e) := by
  have h' : hexRelated F Aᶜ seed e :=
    ReflTransGen.mono (fun a b step => ⟨(isCutEdge_compl A a).mpr step.1,
      (isCutEdge_compl A b).mpr step.2.1,step.2.2⟩) _ _ h
  simpa only [compl_compl] using hexOutsideWalk hs ((isCutEdge_compl A seed).mpr cut) h'

#print axioms hexInterface_other_boundary
#print axioms hexOutsideWalk
#print axioms hexInsideWalk

end
end KiwiLean.R404.Triangular

