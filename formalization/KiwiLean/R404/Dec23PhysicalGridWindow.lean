import KiwiLean.R404.Dec23OpenBiasInterval

import KiwiLean.R404.Dec23PhysicalGridRSW
import KiwiLean.R404.Dec23PhysicalStripRusso
import KiwiLean.R404.TriangularFixedCircuitTranslatedGeometry

/-! Scale control for the §7(i) grid. The grid parameter m is fixed
first, and only then is the common positive price for all grid
tests chosen, independently of the size and shape of the outer
circuit. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem gridFloorEstimates (m : ℕ) {l : ℕ} (hl : 4000*(m+1)≤l) :
    let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
    20≤t ∧ 100*(m+1)*t≤l ∧ 2*l≤2000*(m+1)*(t/4) := by
  let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
  have n0 : 0<m+1 := Nat.succ_pos _
  have n0R : 0<((m+1:ℕ):ℝ) := by exact_mod_cast n0
  have hL : 200*(m+1)≤l := (Nat.mul_le_mul_right _ (by norm_num : (200:ℕ)≤4000)).trans hl
  have hlow : (l:ℝ)/(200*((m+1:ℕ):ℝ))≤(t:ℝ) := floor_small_reservoir_scale n0 hL
  have h20r : (20:ℝ)≤(l:ℝ)/(200*((m+1:ℕ):ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H : (4000:ℝ)*((m+1:ℕ):ℝ)≤(l:ℝ) := by exact_mod_cast hl
    linarith only [H]
  have h20 : 20≤t := by exact_mod_cast h20r.trans hlow
  have hupper : (t:ℝ)≤(l:ℝ)/(100*((m+1:ℕ):ℝ)) := Nat.floor_le (by positivity)
  have ul : 100*(m+1)*t≤l := by
    have H := (le_div_iff₀ (by positivity : 0<100*((m+1:ℕ):ℝ))).mp hupper
    exact_mod_cast (show (100:ℝ)*((m+1:ℕ):ℝ)*(t:ℝ)≤l by simpa only [mul_comm] using H)
  have lu : l≤200*(m+1)*t := by
    have H := (div_le_iff₀ (by positivity : 0<200*((m+1:ℕ):ℝ))).mp hlow
    exact_mod_cast (show (l:ℝ)≤(200:ℝ)*((m+1:ℕ):ℝ)*(t:ℝ) by simpa only [mul_comm] using H)
  refine ⟨h20,ul,?_⟩
  calc
    2*l ≤ 2*(200*(m+1)*t) := Nat.mul_le_mul_left 2 lu
    _ = (400*(m+1))*t := by ring
    _ ≤ (400*(m+1))*(5*(t/4)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2000*(m+1)*(t/4) := by ring

theorem exists_gridOrdinary_of_armWindow (m : ℕ)
    {Λ K B A : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K) (B0 : 0<B) (_A0 : 0<A) :
    ∃ cCross R₀ : ℝ, 0<cCross ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R →
      ∀ {p : Set.Icc (0:ℝ) 1}, |(p:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u ⌊B*R⌋₊ K) →
      ∀ l ≥ 4000*(m+1), (l:ℝ)≤A*R → ∀ (z : Site) (D : Set Site),
        boxAround z (l/10)⊆D → D⊆boxAround z l →
        GridOrdinary p z m ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊ l D cCross := by
  obtain ⟨δ,q,δ0,q0,_dB,H⟩ := record_stripWindow_scale Λ0 K1 B0
  let J := max (2000*(m+1)) ⌈4*A/δ⌉₊
  let R₀ : ℝ := 2/δ
  let a := q^(2*J+1)
  have ap : 0<a := pow_pos q0 _
  refine ⟨min a (a^4),R₀,lt_min ap (pow_pos ap _),by positivity,?_⟩
  intro R hR p near arms l hl lR z D hIn hOut
  have two : 2≤δ*R := by
    have H := (div_le_iff₀ δ0).mp hR
    linarith only [H]
  have R0 : 0<R := (show 0<R₀ by unfold R₀; positivity).trans_le hR
  have δR0 : 0≤δ*R := mul_nonneg δ0.le R0.le
  let M := ⌊δ*R⌋₊
  have M1 : 1≤M := (Nat.le_floor_iff δR0).mpr (by norm_num; linarith only [two])
  have lowerM : δ*R/2≤(M:ℝ) := by
    have f : δ*R < (M:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [f,two]
  have jδ : 4*A≤(J:ℝ)*δ := (div_le_iff₀ δ0).mp
    ((Nat.le_ceil (4*A/δ)).trans (by exact_mod_cast (le_max_right (2000*(m+1)) ⌈4*A/δ⌉₊)))
  have casts : 2*(l:ℝ)≤(J:ℝ)*(M:ℝ) := by
    calc
      _ ≤ 2*(A*R) := mul_le_mul_of_nonneg_left lR (by norm_num)
      _ = (4*A)*R/2 := by ring
      _ ≤ ((J:ℝ)*δ)*R/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right jδ R0.le) (by norm_num)
      _ = (J:ℝ)*(δ*R/2) := by ring
      _ ≤ (J:ℝ)*(M:ℝ) := mul_le_mul_of_nonneg_left lowerM (Nat.cast_nonneg _)
  have range : 2*l≤J*M := by exact_mod_cast casts
  obtain ⟨t20,hScale,hRatio⟩ := gridFloorEstimates m hl
  let t := ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊
  have j0 : 2000*(m+1)≤J := le_max_left _ _
  have hj : 20≤J := (by omega : 20≤2000*(m+1)).trans j0
  have ratio : 2*l≤J*(t/4) := hRatio.trans (Nat.mul_le_mul_right (t/4) j0)
  exact (H (show 1≤δ*R by linarith only [two]) near arms).gridOrdinary
    M1 t20 hj hScale ratio range z hIn hOut

theorem exists_fixedGridOrdinary_of_armWindow (m : ℕ)
    {Λ K B A : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K) (B0 : 0<B) (A0 : 0<A) :
    ∃ cCross R₀ : ℝ, 0<cCross ∧ 0<R₀ ∧ ∀ {R : ℝ}, R₀≤R →
      ∀ {p : Set.Icc (0:ℝ) 1}, |(p:ℝ)-1/2| ≤ Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u ⌊B*R⌋₊ K) →
      ∀ l ≥ 4000*(m+1), (l:ℝ)≤A*R → ∀ (C : AnnularCandidate 0 l) (z : Site) (h0 : 0∉boxAround z l),
        GridOrdinary p z m ⌊(l:ℝ)/(100*((m+1:ℕ):ℝ))⌋₊ l
          ((C.translatedSingleGeometry z h0).interior ()) cCross := by
  obtain ⟨cCross,R₀,hc,h₀,H⟩ := exists_gridOrdinary_of_armWindow m Λ0 K1 B0 A0
  refine ⟨cCross,R₀,hc,h₀,?_⟩
  intro R hR p near arms l hl lR C z h0
  have h20 : 20≤l := (by omega : 20≤4000*(m+1)).trans hl
  have hI : boxAround z (l/10)⊆C.translatedInterior z := by
    intro x hx
    apply C.box_subset_translatedInterior h20
    exact (show latticeDist z x≤l/10 from hx).trans (by omega)
  exact H hR near arms l hl lR z _ hI (C.translatedInterior_subset_box z)

#print axioms gridFloorEstimates
#print axioms exists_gridOrdinary_of_armWindow
#print axioms exists_fixedGridOrdinary_of_armWindow

end
end KiwiLean.R404.Triangular.RectPivotal

