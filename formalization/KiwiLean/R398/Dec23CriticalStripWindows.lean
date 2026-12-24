import KiwiLean.R398.MirrorGrowth
import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R398.ArmMeasure

/-! The exact remaining ordinary RSW input follows from the
finite mirror argument. The narrow aspect increment is iterated
using only the already verified literal square connectors. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

private def p0 : ℝ := 1/4194304

private theorem p0_pos : 0 < p0 := by norm_num [p0]

private theorem horizontalRect_move_lower (x₀ y₀ x y : ℤ) (w h : ℕ) :
    (siteLaw critical).real (horizontalRect x₀ y₀ w h) ≤
      (siteLaw critical).real (horizontalRect x y w h) := by
  let d : Site := (x-x₀,y-y₀)
  have sub : shiftConfig d ⁻¹' horizontalRect x₀ y₀ w h ⊆ horizontalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,p⟩
    refine ⟨d+l,d+r,?_,?_,p.add_left d ?_⟩
    · change x-x₀+l.1=x
      omega
    · change x-x₀+r.1=x+(w:ℤ)
      omega
    · intro z hz
      have h₁ : x₀ ≤ z.1 := hz.2.1.1
      have h₂ : z.1 ≤ x₀+(w:ℤ) := hz.2.1.2
      have h₃ : y₀ ≤ z.2 := hz.2.2.1
      have h₄ : z.2 ≤ y₀+(h:ℤ) := hz.2.2.2
      refine ⟨hz.1,?_⟩
      change (x ≤ x-x₀+z.1 ∧ x-x₀+z.1 ≤ x+(w:ℤ)) ∧ (y ≤ y-y₀+z.2 ∧ y-y₀+z.2 ≤ y+(h:ℤ))
      omega
  exact ((measurePreserving_shiftConfig critical d).measureReal_preimage
    ((local_horizontalRect x₀ y₀ w h).measurableSet (axisRectangle_finite x₀ y₀ w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono sub)

private theorem horizontalRect_shorten {l y : ℤ} {W h w H : ℕ}
    (hw : 0 < w) (hW : w ≤ W) (hh : h ≤ H) :
    horizontalRect l y W h ⊆ horizontalRect l y w H := by
  rintro ω ⟨x₀,x₁,h₀,h₁,p⟩
  obtain ⟨u,v,hu,hv,walk⟩ := p.crosses_coordinate_slab (by omega : l < l+(w:ℤ))
    h₀.le (by omega : l+(w:ℤ) ≤ x₁.1)
  refine ⟨u,v,hu,hv,walk.mono ?_⟩
  intro z hz
  have up : z.2 ≤ y+(h:ℤ) := hz.1.2.2.2
  exact ⟨hz.1.1,hz.2,⟨hz.1.2.2.1,by change z.2 ≤ y+(H:ℤ); omega⟩⟩

private theorem grown_translated_lower {k : ℕ} (hk : 2 ≤ k) (x y : ℤ) :
    p0 ≤ (siteLaw critical).real (horizontalRect x y (16*k) (15*k)) :=
  (grown_crossing_lower hk).trans (horizontalRect_move_lower _ _ _ _ _ _)

private theorem grown_vertical_lower {k : ℕ} (hk : 2 ≤ k) (x y : ℤ) :
    p0 ≤ (siteLaw critical).real (verticalRect x y (15*k) (15*k)) := by
  let μ := siteLaw critical
  let n := 15*k
  let H := horizontalRect 0 0 n n
  let V := verticalRect 0 0 n n
  have h1 : p0 ≤ μ.real H := (grown_translated_lower hk 0 0).trans
    (measureReal_mono (horizontalRect_shorten (by dsimp [n]; omega) (by dsimp [n]; omega) le_rfl))
  have mH := (local_horizontalRect 0 0 n n).measurableSet (axisRectangle_finite 0 0 n n)
  have eq := ((measurePreserving_orientConfig true false critical).measureReal_preimage mH.nullMeasurableSet).symm
  have sub : orientConfig true false ⁻¹' H ⊆ V := by
    rintro ω ⟨l,r,hl,hr,p⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      p.orient_of_mapsTo true false (fun _ h => ⟨h.1,⟨h.2.2,h.2.1⟩⟩)⟩
  exact ((h1.trans eq.le).trans (measureReal_mono sub)).trans (verticalRect_shift_lower x y n n)

private theorem grown_stitched_lower {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    p0^(2*j+1) ≤ (siteLaw critical).real (horizontalRect 0 0 (16*k+j*k) (15*k)) := by
  let μ := siteLaw critical
  induction j with
  | zero => simpa using grown_translated_lower hk 0 0
  | succ j ih =>
    let w := 16*k+j*k
    let n := 15*k
    let x := ((w-n:ℕ):ℤ)
    let E := horizontalRect 0 0 w n
    let F := horizontalRect x 0 (16*k) n
    let G := verticalRect x 0 n n
    have EF : p0 ≤ μ.real F := grown_translated_lower hk x 0
    have EG : p0 ≤ μ.real G := grown_vertical_lower hk x 0
    have fE := axisRectangle_finite 0 0 w n
    have fF := axisRectangle_finite x 0 (16*k) n
    have fG := axisRectangle_finite x 0 n n
    have lE := local_horizontalRect 0 0 w n
    have lF := local_horizontalRect x 0 (16*k) n
    have lG := local_verticalRect x 0 n n
    have uE := upper_horizontalRect 0 0 w n
    have uF := upper_horizontalRect x 0 (16*k) n
    have uG := upper_verticalRect x 0 n n
    have L : p0^2 ≤ μ.real (F ∩ G) := by
      rw [pow_two]
      exact (mul_le_mul EF EG p0_pos.le measureReal_nonneg).trans
        (critical_harris fF fG uF uG lF lG)
    have hw : n ≤ w := by dsimp [n,w]; omega
    have hv : n ≤ 16*k := by dsimp [n]; omega
    have sub : E ∩ (F ∩ G) ⊆ horizontalRect 0 0 (w+(16*k-n)) n := by
      intro ω h
      exact horizontalRect_glue (by dsimp [n]; omega) hw hv h.1
        (by simpa only [zero_add] using h.2.1) (by simpa only [zero_add] using h.2.2)
    have hW : w+(16*k-n) = 16*k+(j+1)*k := by
      dsimp [w,n]; rw [Nat.add_mul,one_mul]; omega
    rw [← hW,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact ((mul_le_mul ih L (pow_nonneg p0_pos.le _) measureReal_nonneg).trans
      (critical_harris fE (fF.union fG) uE (uF.inter uG) lE (lF.inter lG))).trans
        (measureReal_mono sub)

/-- The stitched bound works at every fixed integral aspect ratio, with
a common positive constant for all translates and all heights at least 32. -/
theorem critical_fixed_aspect (M : ℕ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 32 ≤ d → ∀ x y : ℤ,
      c ≤ (siteLaw critical).real (horizontalRect x y (M*d) d) := by
  refine ⟨p0^(2*(M*32)+1), pow_pos p0_pos _, ?_⟩
  intro d hd x y
  let k := d / 16
  have hk : 2 ≤ k := by dsimp [k]; omega
  have bound : M*d ≤ 16*k+(M*32)*k := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left M (show d ≤ 32*k by dsimp [k]; omega)).trans
      (Nat.le_add_left _ _)
  have height : 15*k ≤ d := by dsimp [k]; omega
  exact ((grown_stitched_lower hk (M*32)).trans
    (measureReal_mono (horizontalRect_shorten (by positivity) bound height))).trans
      (horizontalRect_move_lower 0 0 x y _ _)

#print axioms critical_fixed_aspect

private theorem big_strip_lower {n : ℕ} (hn : 32 ≤ n) :
    p0^40001 ≤ (siteLaw critical).real (horizontalRect 0 0 (803*n) n) := by
  let k := n/16
  have hk : 2 ≤ k := by dsimp [k]; omega
  have bound : 803*n ≤ 16*k+20000*k := by dsimp [k] at *; omega
  have height : 15*k ≤ n := by dsimp [k]; omega
  exact (grown_stitched_lower hk 20000).trans
    (measureReal_mono (horizontalRect_shorten (by omega) bound height))

private theorem small_strip_from_opened_box {n : ℕ} (hn : n < 32)
    {ω : Config} (h : boxAround 0 26000 ⊆ openSites ω) : ω ∈ horizontalRect 0 0 (803*n) n := by
  have hW : (0:ℤ) ≤ ((803*n:ℕ):ℤ) := by positivity
  have p : Walk (Icc 0 ((803*n:ℕ):ℤ) ×ˢ ({0} : Set ℤ) : Set Site) (0,0) ((803*n:ℕ),0) :=
    walk_integer_row (mem_singleton _) ⟨le_rfl,hW⟩ ⟨hW,le_rfl⟩
  refine ⟨(0,0),((803*n:ℕ),0),rfl,by simp,p.mono ?_⟩
  intro z hz
  have hx₀ : 0 ≤ z.1 := hz.1.1
  have hx₁ : z.1 ≤ ((803*n:ℕ):ℤ) := hz.1.2
  have hy : z.2=0 := hz.2
  have hz' : z ∈ boxAround 0 26000 := by
    change siteRadius (z-0)≤26000
    rw [sub_zero]
    change max z.1.natAbs z.2.natAbs ≤ 26000
    omega
  exact ⟨h hz',⟨⟨hx₀,by simpa using hx₁⟩,⟨hy.symm.le,by rw [hy]; positivity⟩⟩⟩

/-- The actual, fixed-critical site law has the one ordinary
unconditioned strip crossing bound used by the earlier packet. -/
theorem record_full_strip_bound : ∃ p:ℝ, 0<p ∧ ∀ n:ℕ, 1≤n →
    p≤(siteLaw critical).real (horizontalRect 0 0 (803*n) n) := by
  let μ := siteLaw critical
  let S := (finite_boxAround 0 26000).toFinset
  let E := (S : Set Site).pi (fun _ => ({true} : Set Bool))
  have pE : 0 < μ.real E := by unfold E; rw [all_open]; positivity
  refine ⟨min (p0^40001) (μ.real E),lt_min (pow_pos p0_pos _) pE,?_⟩
  intro n _
  by_cases hn : 32 ≤ n
  · exact (min_le_left _ _).trans (big_strip_lower hn)
  · refine (min_le_right _ _).trans (measureReal_mono ?_)
    intro ω hw
    exact small_strip_from_opened_box (by omega)
      (fun z hz => hw z (by simpa [S] using hz))

/-- All finite-window instances follow from one geometry-only fair-lattice constant. -/
theorem record_critical_strip_windows : ∃ p:ℝ, 0<p ∧ ∀ m:ℕ, RectPivotal.StripWindow critical p m := by
  obtain ⟨p,hp,H⟩:=record_full_strip_bound
  exact ⟨p,hp,fun _ => ⟨hp,fun n hn _ => H n hn⟩⟩

#print axioms record_full_strip_bound
#print axioms record_critical_strip_windows

end
end KiwiLean.R398.Arm

