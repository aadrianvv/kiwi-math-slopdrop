
import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R404.TriangularCylinderHarris

/-! # Exact finite Harris gluing for strips at a varying parameter

A uniformly positive crossing lower bound on 803-by-1 strips
up to a microscopic height supplies every fixed-aspect crossing
out to a fixed multiple of that height. All rectangles below
are literal triangular-lattice cylinders. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Classical
noncomputable section

theorem upper_increasing {E : Set Config} (h : IsUpperSet E) : IncreasingColors E := by
  intro ω ν he hui
  exact h (show ν≤ω from fun z => by
    cases C : ν z
    · exact Bool.false_le _
    · rw [hui z C]) he

theorem local_reads {D : Set Site} {E : Set Config} (h : SiteLocal D E) : ReadsColors D E :=
  fun _ _ he => h he

theorem rect_harris (p : Set.Icc (0:ℝ) 1) {D E : Set Site} (d : D.Finite) (e : E.Finite)
    {A B : Set Config} (uA : IsUpperSet A) (uB : IsUpperSet B)
    (lA : SiteLocal D A) (lB : SiteLocal E B) :
    (siteLaw p).real A * (siteLaw p).real B ≤ (siteLaw p).real (A ∩ B) :=
  siteLaw_finite_harris p d e (local_reads lA) (local_reads lB) (upper_increasing uA) (upper_increasing uB)

private theorem shift_walk {x y : ℤ} {w h : ℕ} {ω : Config} {l r : Site}
    (p : Walk (openSites (shiftConfig (x,y) ω) ∩ axisRectangle 0 0 w h) l r) :
    Walk (openSites ω ∩ axisRectangle x y w h) ((x,y)+l) ((x,y)+r) := by
  apply p.add_left
  intro z hz
  refine ⟨hz.1,?_⟩
  have h₁ : 0 ≤ z.1 := hz.2.1.1
  have h₂ : z.1 ≤ (w:ℤ) := by simpa using hz.2.1.2
  have h₃ : 0 ≤ z.2 := hz.2.2.1
  have h₄ : z.2 ≤ (h:ℤ) := by simpa using hz.2.2.2
  change (x ≤ x+z.1 ∧ x+z.1 ≤ x+(w:ℤ)) ∧ (y ≤ y+z.2 ∧ y+z.2 ≤ y+(h:ℤ))
  omega

theorem move_horizontal (p : Set.Icc (0:ℝ) 1) (x y : ℤ) (w h : ℕ) :
    (siteLaw p).real (horizontalRect 0 0 w h) ≤ (siteLaw p).real (horizontalRect x y w h) := by
  have sub : shiftConfig (x,y) ⁻¹' horizontalRect 0 0 w h ⊆ horizontalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,q⟩
    refine ⟨(x,y)+l,(x,y)+r,?_,?_,shift_walk q⟩
    · change x+l.1 = x
      omega
    · change x+r.1 = x+(w:ℤ)
      omega
  exact ((measurePreserving_shiftConfig p (x,y)).measureReal_preimage
    ((local_horizontalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono sub)

theorem move_vertical (p : Set.Icc (0:ℝ) 1) (x y : ℤ) (w h : ℕ) :
    (siteLaw p).real (verticalRect 0 0 w h) ≤ (siteLaw p).real (verticalRect x y w h) := by
  have sub : shiftConfig (x,y) ⁻¹' verticalRect 0 0 w h ⊆ verticalRect x y w h := by
    rintro ω ⟨b,t,hb,ht,q⟩
    refine ⟨(x,y)+b,(x,y)+t,?_,?_,shift_walk q⟩
    · change y+b.2 = y
      omega
    · change y+t.2 = y+(h:ℤ)
      omega
  exact ((measurePreserving_shiftConfig p (x,y)).measureReal_preimage
    ((local_verticalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono sub)

theorem horizontal_to_vertical (p : Set.Icc (0:ℝ) 1) (x y : ℤ) (w h : ℕ) :
    (siteLaw p).real (horizontalRect 0 0 w h) ≤ (siteLaw p).real (verticalRect x y h w) := by
  have sub : orientConfig true false ⁻¹' horizontalRect 0 0 w h ⊆ verticalRect 0 0 h w := by
    rintro ω ⟨l,r,hl,hr,q⟩
    refine ⟨orientSite true false l,orientSite true false r,hl,hr,
      q.orient_of_mapsTo true false ?_⟩
    intro z hz
    exact ⟨hz.1,⟨hz.2.2,hz.2.1⟩⟩
  exact (((measurePreserving_orientConfig true false p).measureReal_preimage
    ((local_horizontalRect 0 0 w h).measurableSet (axisRectangle_finite 0 0 w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono sub)).trans (move_vertical p x y h w)

theorem crop_horizontal {x y : ℤ} {W h w H : ℕ} (wp : 0<w) (ww : w≤W) (hh : h≤H) :
    horizontalRect x y W h ⊆ horizontalRect x y w H := by
  rintro ω ⟨l,r,hl,hr,p⟩
  obtain ⟨a,b,ha,hb,q⟩ := p.crosses_coordinate_slab
    (by omega : x<x+(w:ℤ)) hl.le (by omega : x+(w:ℤ)≤r.1)
  refine ⟨a,b,ha,hb,q.mono ?_⟩
  intro z hz
  exact ⟨hz.1.1,⟨hz.2,⟨hz.1.2.2.1,by
    have htop := hz.1.2.2.2
    change z.2≤y+(h:ℤ) at htop
    change z.2≤y+(H:ℤ)
    omega⟩⟩⟩

theorem stitched_lower (p : Set.Icc (0:ℝ) 1) {q : ℝ} (q0 : 0≤q)
    {n : ℕ} (hn : 1≤n) (seed : q≤(siteLaw p).real (horizontalRect 0 0 (803*n) n))
    (x y : ℤ) (k : ℕ) :
    q^(2*k+1) ≤ (siteLaw p).real (horizontalRect x y (803*n+k*(802*n)) n) := by
  let μ := siteLaw p
  have translated (x y : ℤ) : q≤μ.real (horizontalRect x y (803*n) n) :=
    seed.trans (move_horizontal p x y _ _)
  have vertical (x y : ℤ) : q≤μ.real (verticalRect x y n n) :=
    (seed.trans (measureReal_mono (crop_horizontal (by omega) (by omega) le_rfl))).trans
      (horizontal_to_vertical p x y n n)
  induction k with
  | zero => simpa using translated x y
  | succ k ih =>
    let w := 803*n+k*(802*n)
    let o : ℤ := x+((w-n:ℕ):ℤ)
    let E := horizontalRect x y w n
    let F := horizontalRect o y (803*n) n
    let G := verticalRect o y n n
    have EF : q ≤ μ.real F := translated o y
    have EG : q ≤ μ.real G := vertical o y
    have fE := axisRectangle_finite x y w n
    have fF := axisRectangle_finite o y (803*n) n
    have fG := axisRectangle_finite o y n n
    have lE := local_horizontalRect x y w n
    have lF := local_horizontalRect o y (803*n) n
    have lG := local_verticalRect o y n n
    have uE := upper_horizontalRect x y w n
    have uF := upper_horizontalRect o y (803*n) n
    have uG := upper_verticalRect o y n n
    have L : q^2 ≤ μ.real (F ∩ G) := by
      rw [pow_two]
      exact (mul_le_mul EF EG q0 measureReal_nonneg).trans
        (rect_harris p fF fG uF uG lF lG)
    have hw : n ≤ w := by dsimp [w]; omega
    have hv : n ≤ 803*n := by omega
    have sub : E ∩ (F ∩ G) ⊆ horizontalRect x y (w+(803*n-n)) n :=
      fun _ hh => horizontalRect_glue (by omega) hw hv hh.1 hh.2.1 hh.2.2
    have hW : w+(803*n-n) = 803*n+(k+1)*(802*n) := by
      dsimp [w]
      rw [Nat.add_mul,one_mul]
      omega
    rw [← hW,show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    exact ((mul_le_mul ih L (pow_nonneg q0 _) measureReal_nonneg).trans
      (rect_harris p fE (fF.union fG) uE (uF.inter uG) lE (lF.inter lG))).trans
        (measureReal_mono sub)

structure StripWindow (p : Set.Icc (0:ℝ) 1) (q : ℝ) (m : ℕ) : Prop where
  pos : 0<q
  lower : ∀ n : ℕ, 1≤n → n≤m → q≤(siteLaw p).real (horizontalRect 0 0 (803*n) n)

theorem StripWindow.horizontal {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    (x y : ℤ) {w h j : ℕ} (hw : 0<w) (hh : 0<h) (aspect : w≤j*h) (range : w≤j*m) :
    q^(2*j+1) ≤ (siteLaw p).real (horizontalRect x y w h) := by
  let n := min m h
  have hn : 1≤n := by dsimp [n];omega
  have hm' : n≤m := min_le_left _ _
  have hh' : n≤h := min_le_right _ _
  have ww : w≤j*n := by
    unfold n
    rcases le_total m h with le|le
    · rwa [min_eq_left le]
    · rwa [min_eq_right le]
  have wide : j*n≤803*n+j*(802*n) :=
    (Nat.mul_le_mul_left j (by omega : n≤802*n)).trans (Nat.le_add_left _ _)
  exact (stitched_lower p H.pos.le hn (H.lower n hn hm') x y j).trans
    (measureReal_mono (crop_horizontal hw (ww.trans wide) hh'))

theorem StripWindow.vertical {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    (x y : ℤ) {w h j : ℕ} (hw : 0<w) (hh : 0<h) (aspect : w≤j*h) (range : w≤j*m) :
    q^(2*j+1) ≤ (siteLaw p).real (verticalRect x y h w) :=
  (H.horizontal hm 0 0 hw hh aspect range).trans (horizontal_to_vertical p x y w h)

#print axioms StripWindow.horizontal
#print axioms StripWindow.vertical

end
end KiwiLean.R404.Triangular.RectPivotal

