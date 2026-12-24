import KiwiLean.R404.TriangularLargeArmCrossing
import Mathlib.Data.ZMod.Basic

/-! R404 supercritical geometry: the oriented cut edges of the
actual triangular lattice, with both unit faces per lattice square.
A component linked across faces gives a Z/2 cocycle and projects to
an actual closed-site walk once the inside sites form the origin
cluster. No Jordan-curve or exterior-boundary axiom is used. -/

noncomputable section

open Set Relation Finset Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

inductive EdgeAxis where
  | horizontal | vertical | diagonal
  deriving DecidableEq

abbrev CutEdge := ℤ × ℤ × EdgeAxis

def hEdge (i j : ℤ) : CutEdge := (i,j,.horizontal)
def vEdge (i j : ℤ) : CutEdge := (i,j,.vertical)
def dEdge (i j : ℤ) : CutEdge := (i,j,.diagonal)

def cutEdgeStart : CutEdge → Site
  | (i,j,.horizontal) => (i,j)
  | (i,j,.vertical) => (i,j)
  | (i,j,.diagonal) => (i,j+1)

def cutEdgeEnd : CutEdge → Site
  | (i,j,.horizontal) => (i+1,j)
  | (i,j,.vertical) => (i,j+1)
  | (i,j,.diagonal) => (i+1,j)

theorem cutEdge_adjacent (e : CutEdge) : adjacent (cutEdgeStart e) (cutEdgeEnd e) := by
  rcases e with ⟨i,j,a⟩
  cases a with
  | horizontal => exact Or.inl ⟨by change |i+1-i| = 1; rw [show i+1-i=1 by omega]; norm_num,rfl⟩
  | vertical => exact Or.inr (Or.inl ⟨rfl,by change |j+1-j| = 1; rw [show j+1-j=1 by omega]; norm_num⟩)
  | diagonal =>
      exact Or.inr (Or.inr ⟨by change i+1+j = i+(j+1); omega,
        by change |i+1-i| = 1; rw [show i+1-i=1 by omega]; norm_num⟩)

def isCutEdge (A : Set Site) (e : CutEdge) : Prop :=
  (cutEdgeStart e ∈ A ∧ cutEdgeEnd e ∉ A) ∨ (cutEdgeEnd e ∈ A ∧ cutEdgeStart e ∉ A)

theorem isCutEdge_iff (A : Set Site) (e : CutEdge) :
    isCutEdge A e ↔ ¬ (cutEdgeStart e ∈ A ↔ cutEdgeEnd e ∈ A) := by
  unfold isCutEdge
  tauto

def cutOutside (A : Set Site) (e : CutEdge) : Site :=
  if cutEdgeStart e ∈ A then cutEdgeEnd e else cutEdgeStart e

theorem cutOutside_mem_endpoints (A : Set Site) (e : CutEdge) :
    cutOutside A e = cutEdgeStart e ∨ cutOutside A e = cutEdgeEnd e := by
  unfold cutOutside
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem cutOutside_notMem (A : Set Site) {e : CutEdge} (he : isCutEdge A e) :
    cutOutside A e ∉ A := by
  unfold cutOutside
  rcases he with h | h
  · rw [ite_eq_left h.1]
    exact h.2
  · rw [ite_eq_right h.2]
    exact h.2

theorem cutOutside_adjacent_inside (A : Set Site) {e : CutEdge} (he : isCutEdge A e) :
    ∃ a ∈ A, adjacent a (cutOutside A e) := by
  unfold cutOutside
  rcases he with h | h
  · rw [ite_eq_left h.1]
    exact ⟨_,h.1,cutEdge_adjacent e⟩
  · rw [ite_eq_right h.2]
    exact ⟨_,h.1,adjacent_symm (cutEdge_adjacent e)⟩

theorem cutOutside_closed_originCluster {ω : Config} {e : CutEdge}
    (he : isCutEdge (originCluster ω) e) : ω (cutOutside (originCluster ω) e) = false := by
  obtain ⟨a,ha,hae⟩ := cutOutside_adjacent_inside (originCluster ω) he
  by_contra ht
  have ht' : cutOutside (originCluster ω) e ∈ openSites ω := by
    change ω (cutOutside (originCluster ω) e) = true
    exact Bool.eq_true_of_not_eq_false ht
  exact cutOutside_notMem (originCluster ω) he
    (mem_originCluster_iff_walk.mpr ((mem_originCluster_iff_walk.mp ha).tail hae ht'))

def faceEdges (i j : ℤ) (upper : Bool) : Finset CutEdge :=
  if upper then {dEdge i j,vEdge (i+1) j,hEdge i (j+1)} else {vEdge i j,dEdge i j,hEdge i j}

def faceSites (i j : ℤ) (upper : Bool) : Finset Site :=
  if upper then {(i,j+1),(i+1,j),(i+1,j+1)} else {(i,j),(i,j+1),(i+1,j)}

theorem edgeEndpoints_mem_faceSites {i j : ℤ} {upper : Bool} {e : CutEdge} (he : e ∈ faceEdges i j upper) :
    cutEdgeStart e ∈ faceSites i j upper ∧ cutEdgeEnd e ∈ faceSites i j upper := by
  cases upper <;> simp only [faceEdges,Bool.false_eq_true,ite_true,ite_false,Finset.mem_insert,
    Finset.mem_singleton] at he
  all_goals
    rcases he with rfl | rfl | rfl
    all_goals simp [faceSites,hEdge,vEdge,dEdge,cutEdgeStart,cutEdgeEnd]

theorem faceSites_adjacent_or_eq {i j : ℤ} {upper : Bool} {a b : Site}
    (ha : a ∈ faceSites i j upper) (hb : b ∈ faceSites i j upper) : a = b ∨ adjacent a b := by
  cases upper <;>
    simp only [faceSites,Bool.false_eq_true,ite_true,ite_false,Finset.mem_insert,
      Finset.mem_singleton] at ha hb
  all_goals
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (cutEdge_adjacent (vEdge i j))
  · exact Or.inr (cutEdge_adjacent (hEdge i j))
  · exact Or.inr (adjacent_symm (cutEdge_adjacent (vEdge i j)))
  · exact Or.inl rfl
  · exact Or.inr (cutEdge_adjacent (dEdge i j))
  · exact Or.inr (adjacent_symm (cutEdge_adjacent (hEdge i j)))
  · exact Or.inr (adjacent_symm (cutEdge_adjacent (dEdge i j)))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (cutEdge_adjacent (dEdge i j))
  · exact Or.inr (cutEdge_adjacent (hEdge i (j+1)))
  · exact Or.inr (adjacent_symm (cutEdge_adjacent (dEdge i j)))
  · exact Or.inl rfl
  · exact Or.inr (cutEdge_adjacent (vEdge (i+1) j))
  · exact Or.inr (adjacent_symm (cutEdge_adjacent (hEdge i (j+1))))
  · exact Or.inr (adjacent_symm (cutEdge_adjacent (vEdge (i+1) j)))
  · exact Or.inl rfl

def cutStep (A : Set Site) (e f : CutEdge) : Prop :=
  isCutEdge A e ∧ isCutEdge A f ∧ ∃ i j upper, e ∈ faceEdges i j upper ∧ f ∈ faceEdges i j upper

def cutComponent (A : Set Site) (seed : CutEdge) : Set CutEdge :=
  {e | ReflTransGen (cutStep A) seed e}

theorem mem_cutComponent_isCut (A : Set Site) {seed e : CutEdge} (hSeed : isCutEdge A seed)
    (he : e ∈ cutComponent A seed) : isCutEdge A e := by
  rcases he with _ | ⟨_,h⟩
  · exact hSeed
  · exact h.2.1

theorem cutStep_outside_adjacent_or_eq (A : Set Site) {e f : CutEdge} (h : cutStep A e f) :
    cutOutside A e = cutOutside A f ∨ adjacent (cutOutside A e) (cutOutside A f) := by
  obtain ⟨i,j,upper,he,hf⟩ := h.2.2
  have hE := edgeEndpoints_mem_faceSites he
  have hF := edgeEndpoints_mem_faceSites hf
  exact faceSites_adjacent_or_eq
    ((cutOutside_mem_endpoints A e).elim (fun h => h.symm ▸ hE.1) (fun h => h.symm ▸ hE.2))
    ((cutOutside_mem_endpoints A f).elim (fun h => h.symm ▸ hF.1) (fun h => h.symm ▸ hF.2))

theorem cutComponent_outside_walk {ω : Config} {seed e : CutEdge}
    (hSeed : isCutEdge (originCluster ω) seed) (he : e ∈ cutComponent (originCluster ω) seed) :
    Walk {x | ω x = false} (cutOutside (originCluster ω) seed) (cutOutside (originCluster ω) e) := by
  induction he with
  | refl => exact Walk.refl (cutOutside_closed_originCluster hSeed)
  | tail _ hStep ih =>
    rcases cutStep_outside_adjacent_or_eq (originCluster ω) hStep with h | h
    · exact h ▸ ih
    · exact ih.tail h (cutOutside_closed_originCluster hStep.2.1)

def componentMark (A : Set Site) (seed e : CutEdge) : ZMod 2 :=
  if e ∈ cutComponent A seed then 1 else 0

theorem componentMark_zero_of_not_cut (A : Set Site) {seed e : CutEdge} (hSeed : isCutEdge A seed)
    (he : ¬ isCutEdge A e) : componentMark A seed e = 0 := by
  unfold componentMark
  rw [ite_eq_right (fun h => he (mem_cutComponent_isCut A hSeed h))]

theorem componentMark_eq_of_cuts_in_face (A : Set Site) (seed : CutEdge) {e f : CutEdge}
    (he : isCutEdge A e) (hf : isCutEdge A f) {i j : ℤ} {upper : Bool}
    (heF : e ∈ faceEdges i j upper) (hfF : f ∈ faceEdges i j upper) :
    componentMark A seed e = componentMark A seed f := by
  have heq : e ∈ cutComponent A seed ↔ f ∈ cutComponent A seed :=
    ⟨fun h => h.tail ⟨he,hf,i,j,upper,heF,hfF⟩,fun h => h.tail ⟨hf,he,i,j,upper,hfF,heF⟩⟩
  simp only [componentMark,heq]

theorem zmod2_add_self (z : ZMod 2) : z+z = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]

theorem componentMark_face_add (A : Set Site) {seed : CutEdge} (hSeed : isCutEdge A seed)
    {e f g : CutEdge} {i j : ℤ} {upper : Bool}
    (heF : e ∈ faceEdges i j upper) (hfF : f ∈ faceEdges i j upper) (hgF : g ∈ faceEdges i j upper)
    (hab : cutEdgeEnd e = cutEdgeStart f) (hbc : cutEdgeEnd f = cutEdgeEnd g)
    (hac : cutEdgeStart e = cutEdgeStart g) :
    componentMark A seed e + componentMark A seed f = componentMark A seed g := by
  let a := cutEdgeStart e
  let b := cutEdgeEnd e
  let c := cutEdgeEnd f
  have heC : isCutEdge A e ↔ ¬ (a ∈ A ↔ b ∈ A) := isCutEdge_iff A e
  have hfC : isCutEdge A f ↔ ¬ (b ∈ A ↔ c ∈ A) := by
    rw [isCutEdge_iff]
    change (¬ (cutEdgeStart f ∈ A ↔ c ∈ A)) ↔ _
    rw [← hab]
  have hgC : isCutEdge A g ↔ ¬ (a ∈ A ↔ c ∈ A) := by
    rw [isCutEdge_iff,← hac,← hbc]
  by_cases he : a ∈ A ↔ b ∈ A
  · have hE := componentMark_zero_of_not_cut A hSeed (fun h => (heC.mp h) he)
    by_cases hf : b ∈ A ↔ c ∈ A
    · have hF := componentMark_zero_of_not_cut A hSeed (fun h => (hfC.mp h) hf)
      have hG := componentMark_zero_of_not_cut A hSeed (fun h => (hgC.mp h) (he.trans hf))
      rw [hE,hF,hG,zero_add]
    · have hg : ¬ (a ∈ A ↔ c ∈ A) := fun h => hf (he.symm.trans h)
      rw [hE,zero_add,componentMark_eq_of_cuts_in_face A seed (hfC.mpr hf) (hgC.mpr hg) hfF hgF]
  · by_cases hf : b ∈ A ↔ c ∈ A
    · have hF := componentMark_zero_of_not_cut A hSeed (fun h => (hfC.mp h) hf)
      have hg : ¬ (a ∈ A ↔ c ∈ A) := fun h => he (h.trans hf.symm)
      rw [hF,add_zero,componentMark_eq_of_cuts_in_face A seed (heC.mpr he) (hgC.mpr hg) heF hgF]
    · have hg : a ∈ A ↔ c ∈ A := by tauto
      have hG := componentMark_zero_of_not_cut A hSeed (fun h => (hgC.mp h) hg)
      rw [hG,componentMark_eq_of_cuts_in_face A seed (heC.mpr he) (hfC.mpr hf) heF hfF,zmod2_add_self]

theorem componentMark_lower_face (A : Set Site) {seed : CutEdge} (hSeed : isCutEdge A seed) (i j : ℤ) :
    componentMark A seed (vEdge i j) + componentMark A seed (dEdge i j) = componentMark A seed (hEdge i j) :=
  componentMark_face_add A hSeed (i := i) (j := j) (upper := false) (by simp [faceEdges]) (by simp [faceEdges])
    (by simp [faceEdges]) rfl rfl rfl

theorem componentMark_upper_face (A : Set Site) {seed : CutEdge} (hSeed : isCutEdge A seed) (i j : ℤ) :
    componentMark A seed (dEdge i j) + componentMark A seed (vEdge (i+1) j) = componentMark A seed (hEdge i (j+1)) :=
  componentMark_face_add A hSeed (i := i) (j := j) (upper := true) (by simp [faceEdges]) (by simp [faceEdges])
    (by simp [faceEdges]) rfl rfl rfl

#print axioms cutComponent_outside_walk
#print axioms componentMark_lower_face
#print axioms componentMark_upper_face

end KiwiLean.R404.Triangular
