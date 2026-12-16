
import KiwiLean.R404.TriangularReservoirGridEvents
import KiwiLean.R404.TriangularRectRSWGlue

/-! Exact finite rectangle supports for the many-box grid in FISHER
§7(i). Each bridge lies in the central square; the start extends
strictly outside the whole enclosing square. No planar shape of the
outer circuit other than its inner and outer square bounds is used. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set
open scoped ENNReal Classical
noncomputable section

theorem translated_array_fst {m : ℕ} (z : Site) (t : ℕ) (a : Fin m × Fin m) :
    (translatedReservoirArrayCenter z t a).1 = z.1+6*(t:ℤ)*((a.1.val:ℤ)+1) := by
  change z.1+(reservoirArrayCenter t a).1=_
  rw [reservoirArrayCenter_fst]

theorem translated_array_snd {m : ℕ} (z : Site) (t : ℕ) (a : Fin m × Fin m) :
    (translatedReservoirArrayCenter z t a).2 = z.2+6*(t:ℤ)*((a.2.val:ℤ)+1) := by
  change z.2+(reservoirArrayCenter t a).2=_
  rw [reservoirArrayCenter_snd]

theorem translated_array_horizontal {m t : ℕ} (z : Site) {i j : Fin m × Fin m}
    (h₁ : j.1.val=i.1.val+1) (h₂ : i.2=j.2) :
    (translatedReservoirArrayCenter z t j).1 =
      (translatedReservoirArrayCenter z t i).1+(6*t:ℕ) ∧
    (translatedReservoirArrayCenter z t j).2 = (translatedReservoirArrayCenter z t i).2 := by
  constructor
  · rw [translated_array_fst,translated_array_fst,h₁]
    push_cast
    ring
  · rw [translated_array_snd,translated_array_snd,h₂]

theorem translated_array_vertical {m t : ℕ} (z : Site) {i j : Fin m × Fin m}
    (h₁ : i.1=j.1) (h₂ : j.2.val=i.2.val+1) :
    (translatedReservoirArrayCenter z t j).1 = (translatedReservoirArrayCenter z t i).1 ∧
    (translatedReservoirArrayCenter z t j).2 =
      (translatedReservoirArrayCenter z t i).2+(6*t:ℕ) := by
  constructor
  · rw [translated_array_fst,translated_array_fst,h₁]
  · rw [translated_array_snd,translated_array_snd,h₂]
    push_cast
    ring

def gridBridgeRegion {m : ℕ} (z : Site) (t : ℕ) (e : ReservoirGridEdge m) : Set Site :=
  let a := translatedReservoirArrayCenter z t e.val.1
  if e.val.2.1.val=e.val.1.1.val+1 then axisRectangle a.1 a.2 (6*t) (t/4)
  else axisRectangle a.1 a.2 (t/4) (6*t)

theorem gridBridgeRegion_finite {m : ℕ} (z : Site) (t : ℕ) (e : ReservoirGridEdge m) :
    (gridBridgeRegion z t e).Finite := by
  unfold gridBridgeRegion
  split <;> exact axisRectangle_finite _ _ _ _

def gridBridgeSites {m : ℕ} (z : Site) (t : ℕ) (e : ReservoirGridEdge m) : Finset Site :=
  (gridBridgeRegion_finite z t e).toFinset

@[simp] theorem coe_gridBridgeSites {m : ℕ} (z : Site) (t : ℕ) (e : ReservoirGridEdge m) :
    (gridBridgeSites z t e : Set Site)=gridBridgeRegion z t e := by simp [gridBridgeSites]

def gridStartCenter (m : ℕ) (z : Site) (t : ℕ) : Site :=
  translatedReservoirArrayCenter (m:=m+1) z t (0,0)

def gridStartRegion (m : ℕ) (z : Site) (t l : ℕ) : Set Site :=
  axisRectangle (gridStartCenter m z t).1 (gridStartCenter m z t).2 (2*l) (t/4)

def gridStartSites (m : ℕ) (z : Site) (t l : ℕ) : Finset Site :=
  (axisRectangle_finite (gridStartCenter m z t).1 (gridStartCenter m z t).2 (2*l) (t/4)).toFinset

@[simp] theorem coe_gridStartSites (m : ℕ) (z : Site) (t l : ℕ) :
    (gridStartSites m z t l : Set Site)=gridStartRegion m z t l := by simp [gridStartSites,gridStartRegion]

theorem axisRectangle_subset_box_of_corners {a : Site} {z : Site} {L w h : ℕ}
    (hlo : a∈boxAround z L) (hhi : (a.1+(w:ℤ),a.2+(h:ℤ))∈boxAround z L) :
    axisRectangle a.1 a.2 w h ⊆ boxAround z L := by
  intro x hx
  rw [boxAround_eq_prod] at hlo hhi ⊢
  exact ⟨⟨hlo.1.1.trans hx.1.1,hx.1.2.trans hhi.1.2⟩,
    ⟨hlo.2.1.trans hx.2.1,hx.2.2.trans hhi.2.2⟩⟩

theorem gridBridgeRegion_central {m t l : ℕ} (z : Site) (hScale : 100*(m+1)*t≤l)
    (e : ReservoirGridEdge m) :
    gridBridgeRegion z t e ⊆ boxAround z (l/10) := by
  let a := translatedReservoirArrayCenter z t e.val.1
  let b := translatedReservoirArrayCenter z t e.val.2
  have ha : a∈boxAround z (l/10) := translatedReservoirArrayBox_subset z hScale e.val.1 (by
    change a∈boxAround a t
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩)
  have hb : boxAround b t⊆boxAround z (l/10) := translatedReservoirArrayBox_subset z hScale e.val.2
  rcases e.property with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have H : b.1=a.1+(6*t:ℕ) ∧ b.2=a.2 := translated_array_horizontal z h₁ h₂
    have eB : (a.1+((6*t:ℕ):ℤ),a.2+((t/4:ℕ):ℤ))∈boxAround b t := by
      rw [boxAround_eq_prod]
      constructor <;> constructor <;> dsimp only <;> omega
    simpa only [gridBridgeRegion,ite_eq_left h₁,a] using axisRectangle_subset_box_of_corners ha (hb eB)
  · have no : e.val.2.1.val≠e.val.1.1.val+1 := by rw [h₁];omega
    have H : b.1=a.1 ∧ b.2=a.2+(6*t:ℕ) := translated_array_vertical z h₁ h₂
    have eB : (a.1+((t/4:ℕ):ℤ),a.2+((6*t:ℕ):ℤ))∈boxAround b t := by
      rw [boxAround_eq_prod]
      constructor <;> constructor <;> dsimp only <;> omega
    simpa only [gridBridgeRegion,ite_eq_right no,a] using axisRectangle_subset_box_of_corners ha (hb eB)

theorem gridStart_crossing_sub {m t l : ℕ} (z : Site) (hl : 0<l)
    {D : Set Site} (hOut : D⊆boxAround z l) :
    horizontalRect (gridStartCenter m z t).1 (gridStartCenter m z t).2 (2*l) (t/4) ⊆
      (SupportedColorTest.openWalkTest (gridStartSites m z t l)
        (boxAround (gridStartCenter m z t) (t/4)) Dᶜ).event := by
  let a := gridStartCenter m z t
  intro ω h
  obtain ⟨x,y,hx,hy,path⟩ := h
  change x.1=a.1 at hx
  change y.1=a.1+((2*l:ℕ):ℤ) at hy
  refine ⟨x,?_,y,?_,?_⟩
  · have hlo : a.2≤x.2 := path.1.2.2.1
    have hhi : x.2≤a.2+((t/4:ℕ):ℤ) := path.1.2.2.2
    change x∈boxAround a (t/4)
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,hhi⟩⟩
  · intro hY
    have yBox := hOut hY
    rw [boxAround_eq_prod] at yBox
    have yHi : y.1≤z.1+(l:ℤ) := yBox.1.2
    have aHi : z.1≤a.1 := by
      unfold a gridStartCenter
      rw [translated_array_fst]
      have h : (0:ℤ)≤6*(t:ℤ)*((((0:Fin (m+1)).val:ℤ))+1) := by positivity
      exact le_add_of_nonneg_right h
    omega
  · rw [coe_gridStartSites]
    exact path

theorem horizontal_gridLink_crossing_sub {a b : Site} {t : ℕ} {S : Finset Site}
    (h₁ : b.1=a.1+(6*t:ℕ)) (h₂ : b.2=a.2)
    (hS : axisRectangle a.1 a.2 (6*t) (t/4) ⊆ (S:Set Site)) :
    horizontalRect a.1 a.2 (6*t) (t/4) ⊆ (SupportedColorTest.openWalkTest S
      (boxAround a (t/4)) (boxAround b (t/4))).event := by
  intro ω h
  obtain ⟨x,y,hx,hy,path⟩ := h
  refine ⟨x,?_,y,?_,path.mono (inter_subset_inter_right _ hS)⟩
  · have hlo : a.2≤x.2 := path.1.2.2.1
    have hhi : x.2≤a.2+((t/4:ℕ):ℤ) := path.1.2.2.2
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,hhi⟩⟩
  · have hlo : a.2≤y.2 := path.target_mem.2.2.1
    have hhi : y.2≤a.2+((t/4:ℕ):ℤ) := path.target_mem.2.2.2
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem vertical_gridLink_crossing_sub {a b : Site} {t : ℕ} {S : Finset Site}
    (h₁ : b.1=a.1) (h₂ : b.2=a.2+(6*t:ℕ))
    (hS : axisRectangle a.1 a.2 (t/4) (6*t) ⊆ (S:Set Site)) :
    verticalRect a.1 a.2 (t/4) (6*t) ⊆ (SupportedColorTest.openWalkTest S
      (boxAround a (t/4)) (boxAround b (t/4))).event := by
  intro ω h
  obtain ⟨x,y,hx,hy,path⟩ := h
  refine ⟨x,?_,y,?_,path.mono (inter_subset_inter_right _ hS)⟩
  · have hlo : a.1≤x.1 := path.1.2.1.1
    have hhi : x.1≤a.1+((t/4:ℕ):ℤ) := path.1.2.1.2
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,hhi⟩,⟨by omega,by omega⟩⟩
  · have hlo : a.1≤y.1 := path.target_mem.2.1.1
    have hhi : y.1≤a.1+((t/4:ℕ):ℤ) := path.target_mem.2.1.2
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

#print axioms gridBridgeRegion_central
#print axioms gridStart_crossing_sub
#print axioms horizontal_gridLink_crossing_sub
#print axioms vertical_gridLink_crossing_sub

end
end KiwiLean.R404.Triangular.RectPivotal

