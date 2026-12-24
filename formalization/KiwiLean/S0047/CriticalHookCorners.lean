import OAI.RepresentationTheory.Saxl.Basic
import Mathlib.Tactic
/-! Genuine incidence geometry of the critical-hook argument, §6. The retained object
is an actual Young diagram. Erasing any retained original staircase corner adds an
isolated skew box and leaves every other isolated skew box unchanged; and, in reverse,
the isolated skew boxes are precisely the available corner restorations. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

abbrev Cell := ℕ × ℕ
def corners (m : ℕ) : Finset Cell := (range m).image fun i=>(i,m-1-i)
@[simp] theorem mem_corners {m i j : ℕ} : (i,j)∈corners m ↔ i+j+1=m := by
  simp only [corners,mem_image,mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨k,h,rfl,rfl⟩;omega
  · intro h;exact ⟨i,by omega,rfl,by omega⟩
@[simp] theorem card_corners (m : ℕ) : (corners m).card=m := by
  rw [corners,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h),Finset.card_range]

def deleted (m : ℕ) (μ : YoungDiagram) : Finset Cell := (staircase m).cells \ μ.cells
def step (x y : Cell) : Prop :=
  (x.1+1=y.1 ∧ x.2=y.2) ∨ (x.1=y.1 ∧ x.2+1=y.2)
def adj (x y : Cell) : Prop := step x y ∨ step y x
def isolated (D : Finset Cell) (x : Cell) : Prop := x∈D ∧ ∀y∈D,¬adj x y
def restorable (μ : YoungDiagram) (x : Cell) : Prop :=
  x∉μ ∧ ∀y≤x,y≠x→y∈μ

lemma adj_symm {x y : Cell} : adj x y→adj y x := Or.symm
lemma not_adj_self (x : Cell) : ¬adj x x := by simp [adj,step]

theorem retained_corner_count (m : ℕ) (μ : YoungDiagram) :
    m-(deleted m μ).card ≤ ((corners m)∩μ.cells).card := by
  have sub : corners m ⊆ (staircase m).cells := by
    rintro ⟨i,j⟩ hi
    have := mem_corners.mp hi
    exact mem_staircase.mpr (by omega)
  have bd := Finset.card_le_card (Finset.sdiff_subset_sdiff_left (u:=μ.cells) sub)
  have eq := Finset.card_sdiff_add_card_inter (corners m) μ.cells
  rw [card_corners] at eq
  unfold deleted
  omega

theorem isolated_iff_corner_restorable {m : ℕ} (μ : YoungDiagram) (x : Cell) :
    isolated (deleted m μ) x ↔ x∈corners m ∧ restorable μ x := by
  rcases x with ⟨i,j⟩
  constructor
  · rintro ⟨hx,apart⟩
    obtain ⟨outer,off⟩:=Finset.mem_sdiff.mp hx
    have le:=mem_staircase.mp outer
    have corner : i+j+1=m := by
      by_contra! no
      have right : (i+1,j)∈deleted m μ := Finset.mem_sdiff.mpr
        ⟨mem_staircase.mpr (by omega),fun h=>off (μ.up_left_mem (by omega) (by rfl) h)⟩
      exact apart _ right (Or.inl (Or.inl ⟨rfl,rfl⟩))
    refine ⟨mem_corners.mpr corner,off,?_⟩
    rintro ⟨k,l⟩ ⟨hi,hj⟩ neq
    change k ≤ i at hi
    change l ≤ j at hj
    by_cases small : k < i
    · have nb : (i-1,j)∈μ := by
        by_contra no
        have D : (i-1,j)∈deleted m μ := Finset.mem_sdiff.mpr ⟨mem_staircase.mpr (by omega),no⟩
        exact apart _ D (Or.inr (Or.inl ⟨by change i-1+1=i;omega,rfl⟩))
      exact μ.up_left_mem (by omega) hj nb
    · have eq:k = i := by omega
      have small' : l < j := by
        by_contra! no
        exact neq (Prod.ext eq (by change l = j;omega))
      have nb : (i,j-1)∈μ := by
        by_contra no
        have D : (i,j-1)∈deleted m μ := Finset.mem_sdiff.mpr ⟨mem_staircase.mpr (by omega),no⟩
        exact apart _ D (Or.inr (Or.inr ⟨rfl,by change j-1+1=j;omega⟩))
      exact μ.up_left_mem hi (by omega) nb
  · rintro ⟨corner,off,restore⟩
    have E:=mem_corners.mp corner
    refine ⟨Finset.mem_sdiff.mpr ⟨mem_staircase.mpr (by omega),off⟩,?_⟩
    rintro ⟨k,l⟩ hd adjxy
    obtain ⟨outer,out⟩:=Finset.mem_sdiff.mp hd
    have sz:=mem_staircase.mp outer
    change ((i+1=k ∧ j=l) ∨ (i=k ∧ j+1=l)) ∨ ((k+1=i ∧ l = j) ∨ (k = i ∧ l+1=j)) at adjxy
    rcases adjxy with (p|p)|(p|p)
    · omega
    · omega
    · exact out (restore (k,l) ⟨by change k ≤ i;omega,by change l ≤ j;omega⟩
          (fun eq=>by have := congrArg Prod.fst eq;change k = i at this;omega))
    · exact out (restore (k,l) ⟨by change k ≤ i;omega,by change l ≤ j;omega⟩
          (fun eq=>by have := congrArg Prod.snd eq;change l = j at this;omega))

def eraseCorner (m : ℕ) (μ : YoungDiagram) (bound : μ≤staircase m)
    (x : Cell) (hc : x∈corners m) : YoungDiagram where
  cells:=μ.cells.erase x
  isLowerSet:=by
    rintro ⟨i,j⟩ ⟨k,l⟩ ⟨hi,hj⟩ hb
    obtain ⟨neq,hit⟩:=Finset.mem_erase.mp hb
    refine Finset.mem_erase.mpr ⟨?_,μ.up_left_mem hi hj hit⟩
    rintro eq
    subst x
    have V:=mem_corners.mp hc
    have W:=mem_staircase.mp (bound hit)
    exact neq (Prod.ext (by change i = k;change k ≤ i at hi;change l ≤ j at hj;omega)
                       (by change j = l;change k ≤ i at hi;change l ≤ j at hj;omega))

theorem deleted_erase {m : ℕ} {μ : YoungDiagram} (bound : μ≤staircase m)
    {x : Cell} (corner : x∈corners m) :
    deleted m (eraseCorner m μ bound x corner)=insert x (deleted m μ) := by
  rcases x with ⟨i,j⟩
  ext y
  by_cases eq:y=(i,j)
  · subst y
    have F: (i,j)∈(staircase m).cells := mem_staircase.mpr (by have := mem_corners.mp corner;omega)
    simp [deleted,eraseCorner,F]
  · simp [deleted,eraseCorner,eq]

theorem isolated_erase {m : ℕ} {μ : YoungDiagram} (bound : μ≤staircase m)
    {x : Cell} (corner : x∈corners m) (retained : x∈μ) (y : Cell) :
    isolated (deleted m (eraseCorner m μ bound x corner)) y ↔ y=x ∨ isolated (deleted m μ) y := by
  rw [deleted_erase]
  have sep (z : Cell) (hz : z∈deleted m μ) : ¬adj x z := by
    rcases x with ⟨i,j⟩;rcases z with ⟨k,l⟩
    obtain ⟨ot,off⟩:=Finset.mem_sdiff.mp hz
    have E:=mem_corners.mp corner
    have F:=mem_staircase.mp ot
    change ¬(((i+1=k ∧ j=l) ∨ (i=k ∧ j+1=l)) ∨ ((k+1=i ∧ l = j) ∨ (k = i ∧ l+1=j)))
    rintro ((p|p)|(p|p))
    · omega
    · omega
    · exact off (μ.up_left_mem (by omega) (by omega) retained)
    · exact off (μ.up_left_mem (by omega) (by omega) retained)
  constructor
  · rintro ⟨hy,ha⟩
    rcases Finset.mem_insert.mp hy with eq|old
    · exact Or.inl eq
    · exact Or.inr ⟨old,fun z hz=>ha z (Finset.mem_insert_of_mem hz)⟩
  · rintro (rfl|⟨old,apart⟩)
    · refine ⟨Finset.mem_insert_self _ _,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|old
      · exact not_adj_self _
      · exact sep _ old
    · refine ⟨Finset.mem_insert_of_mem old,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact fun h=>sep _ old (adj_symm h)
      · exact apart z hz

#print axioms retained_corner_count
#print axioms isolated_iff_corner_restorable
#print axioms isolated_erase
end
end KiwiLean.S0047.CriticalHook
