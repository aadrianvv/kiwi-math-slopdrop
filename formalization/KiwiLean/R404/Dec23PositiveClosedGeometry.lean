import KiwiLean.R404.TriangularRectRSWGlue
import KiwiLean.R404.TriangularCanonicalShieldEvents
import KiwiLean.R404.TriangularPivotalColorSwap
import Mathlib.Tactic

/-! The exact six types of closed shield test are genuine red/black
rectangle crossings with uniformly bounded aspect and width. -/
namespace KiwiLean.R404.Triangular
open Set Finset MeasureTheory Real RectPivotal
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators
noncomputable section

private theorem closed_sites_eq (k l : ℕ) (i : ShieldClosedIndex) :
    (↑(literalShieldClosedTest k l i).sites:Set Site)=shieldClosedWindow k l i := Set.Finite.coe_toFinset _

private theorem flipped_open_eq_closed (ω : Config) : openSites (R398.flipColors ω)=closedSites ω := by
  ext z; simp [R398.flipColors,openSites,closedSites]

private theorem horiz_closed_lower {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m J k l : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (i : ShieldClosedIndex)
    (x y : ℤ) (w h : ℕ) (hw : 0<w) (hh : 0<h) (aspect : w≤J*h) (room : w≤J*m)
    (win : axisRectangle x y w h⊆shieldClosedWindow k l i)
    (start : ∀ z : Site, z.1=x→z∈shieldClosedStart k l i)
    (finish : ∀ z : Site, z.1=x+(w:ℤ)→z∈shieldClosedEnd k l i) :
    q^(2*J+1)≤(siteLaw p).real (literalShieldClosedTest k l i).event := by
  let E := horizontalRect x y w h
  have sub : R398.flipColors ⁻¹' E ⊆ (literalShieldClosedTest k l i).event := by
    rintro ω ⟨a,b,ha,hb,hwalk⟩
    refine ⟨a,start a ha,b,finish b hb,?_⟩
    have W : Walk (closedSites ω∩shieldClosedWindow k l i) a b := by
      rw [flipped_open_eq_closed] at hwalk
      exact hwalk.mono (inter_subset_inter_right _ win)
    rw [← closed_sites_eq k l i] at W
    exact W
  have eq := (measurePreserving_flipColors p).measureReal_preimage
    ((local_horizontalRect x y w h).measurableSet (axisRectangle_finite x y w h)).nullMeasurableSet
  exact ((H.horizontal hm x y hw hh aspect room).trans (eq.symm.le)).trans (measureReal_mono sub)

private theorem vert_closed_lower {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m J k l : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (i : ShieldClosedIndex)
    (x y : ℤ) (w h : ℕ) (hw : 0<w) (hh : 0<h) (aspect : h≤J*w) (room : h≤J*m)
    (win : axisRectangle x y w h⊆shieldClosedWindow k l i)
    (start : ∀ z : Site, z.2=y→z∈shieldClosedStart k l i)
    (finish : ∀ z : Site, z.2=y+(h:ℤ)→z∈shieldClosedEnd k l i) :
    q^(2*J+1)≤(siteLaw p).real (literalShieldClosedTest k l i).event := by
  let E := verticalRect x y w h
  have sub : R398.flipColors ⁻¹' E ⊆ (literalShieldClosedTest k l i).event := by
    rintro ω ⟨a,b,ha,hb,hwalk⟩
    refine ⟨a,start a ha,b,finish b hb,?_⟩
    have W : Walk (closedSites ω∩shieldClosedWindow k l i) a b := by
      rw [flipped_open_eq_closed] at hwalk
      exact hwalk.mono (inter_subset_inter_right _ win)
    rw [← closed_sites_eq k l i] at W
    exact W
  have eq := (measurePreserving_flipColors p).measureReal_preimage
    ((local_verticalRect x y w h).measurableSet (axisRectangle_finite x y w h)).nullMeasurableSet
  exact ((H.vertical hm x y hh hw aspect room).trans (eq.symm.le)).trans (measureReal_mono sub)

private theorem rect_scaledWindow (l : ℕ) (a b c d : ℤ) (w h : ℕ)
    (hw : a*(l:ℤ)+(w:ℤ)=b*(l:ℤ)) (hh : c*(l:ℤ)+(h:ℤ)=d*(l:ℤ)) :
    axisRectangle (a*(l:ℤ)) (c*(l:ℤ)) w h=shieldWindow l a b c d := by
  ext z; simp [axisRectangle,shieldWindow,hw,hh,and_assoc]

/-- Each literal closed test, including labels not in the finite shield
index list, has the same lower bound; its location never changes scale. -/
theorem StripWindow.literal_closed {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m l J k : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (hl : 20≤l) (hJ : 100≤J) (room : 22*l≤J*m)
    (i : ShieldClosedIndex) : q^(2*J+1)≤(siteLaw p).real (literalShieldClosedTest k l i).event := by
  let c := shieldClosedCenter k i
  have aspect4 : 4*l≤J*(2*l) := (by omega : 4*l≤100*(2*l)).trans (Nat.mul_le_mul_right _ hJ)
  have aspect12 : 12*l≤J*(2*l) := (by omega : 12*l≤100*(2*l)).trans (Nat.mul_le_mul_right _ hJ)
  have room4 : 4*l≤J*m := (by omega : 4*l≤22*l).trans room
  have room12 : 12*l≤J*m := (by omega : 12*l≤22*l).trans room
  by_cases h : i.1.val<2
  · let d : ℤ := if i.1=0 then 4 else -6
    have hw : shieldClosedHalfWidth i=2 := by simp [shieldClosedHalfWidth,h]
    have win : shieldClosedWindow k l i=shieldWindow l (c-2) (c+2) d (d+2) := by
      unfold shieldClosedWindow
      dsimp only
      rw [hw,ite_eq_left (by omega : i.1.val<4)]
      have hn : i.1≠2 := by intro he; rw [he] at h; decide at h
      simp only [or_false,hn]
      by_cases h0 : i.1=0 <;> simp [h0,d,c]
    apply horiz_closed_lower H hm i ((c-2)*(l:ℤ)) (d*(l:ℤ)) (4*l) (2*l) (by omega) (by omega) aspect4 room4
    · rw [win,rect_scaledWindow l (c-2) (c+2) d (d+2) _ _] <;> push_cast <;> ring
    · intro z hz; simpa [shieldClosedStart,h,hw,c] using hz
    · intro z hz
      have he : (c-2)*(l:ℤ)+((4*l:ℕ):ℤ)=(c+2)*(l:ℤ) := by push_cast; ring
      rw [he] at hz
      simpa [shieldClosedEnd,h,hw,c] using hz
  · have hw : shieldClosedHalfWidth i=1 := by simp [shieldClosedHalfWidth,h]
    by_cases h4 : i.1.val<4
    · have hlabel : i.1=2 ∨ i.1=3 := by
        by_cases h2 : i.1=2
        · exact Or.inl h2
        · right; apply Fin.ext; have H : i.1.val≠2 := fun he => h2 (Fin.ext he); omega
      let d : ℤ := if i.1=2 then 4 else -6
      have win : shieldClosedWindow k l i=shieldWindow l (c-1) (c+1) d (d+2) := by
        unfold shieldClosedWindow; dsimp only; rw [hw,ite_eq_left h4]
        have hn : i.1≠0 := by intro he; rw [he] at h; exact h (by decide)
        simp only [hn,false_or]
        by_cases h2 : i.1=2 <;> simp [h2,d,c]
      apply vert_closed_lower H hm i ((c-1)*(l:ℤ)) (d*(l:ℤ)) (2*l) (2*l) (by omega) (by omega) (by gcongr;omega) (by omega)
      · rw [win,rect_scaledWindow l (c-1) (c+1) d (d+2) _ _] <;> push_cast <;> ring
      · intro z hz; simpa [shieldClosedStart,h,d] using hz
      · intro z hz
        rcases hlabel with h2|h3
        · have hn : i.1≠3 := by rw [h2]; decide
          simp [d,h2] at hz
          simp [shieldClosedEnd,h,hn]
          push_cast at hz; linarith
        · have hn : i.1≠2 := by rw [h3]; decide
          simp [d,hn] at hz
          simp [shieldClosedEnd,h,h3]
          push_cast at hz; linarith
    · have win : shieldClosedWindow k l i=shieldWindow l (c-1) (c+1) (-6) 6 := by simp [shieldClosedWindow,hw,h4,c]
      apply vert_closed_lower H hm i ((c-1)*(l:ℤ)) (-6*(l:ℤ)) (2*l) (12*l) (by omega) (by omega) aspect12 room12
      · rw [win,rect_scaledWindow l (c-1) (c+1) (-6) 6 _ _] <;> push_cast <;> ring
      · intro z hz
        have hn : i.1≠2 := by intro he; rw [he] at h4; exact h4 (by decide)
        simpa [shieldClosedStart,h,hn] using hz
      · intro z hz
        have hn : i.1≠3 := by intro he; rw [he] at h4; exact h4 (by decide)
        simp [shieldClosedEnd,h,hn]
        push_cast at hz; linarith

#print axioms StripWindow.literal_closed
end KiwiLean.R404.Triangular
