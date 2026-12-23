import KiwiLean.R404.Dec23PositiveClosedGeometry
import KiwiLean.R404.Dec23PositiveBridgeGeometry
import KiwiLean.R404.TriangularCanonicalLocalInputs
import KiwiLean.R404.TriangularCanonicalClosedSides
import KiwiLean.R404.TriangularOrdinarySafeWindow
import KiwiLean.R404.TriangularFixedCircuitStripRSW
import KiwiLean.R404.TriangularRectangleCrossingNative
import Mathlib.Tactic

/-! Native §8–9 positive-record inputs from uniform two-color ordinary
rectangle probabilities and one-arm bounds. The bounded 20–79 closed
shield scales are included by a narrow t≥4 annulus construction. No
record probabilities, conditioning assumption or Fourier bound are inputs. -/
namespace KiwiLean.R404.Triangular
open Set Finset MeasureTheory Real RectPivotal
open KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators
noncomputable section

/-- The same square-side argument works down to radius four with a slightly
larger bounded aspect constant. -/
theorem StripWindow.open_circuit_small {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m) (c : Site)
    {t J : ℕ} (ht : 4≤t) (hJ : 100≤J) (room : 2*t≤J*m) :
    (q^(2*J+1))^4≤(siteLaw p).real (openSurroundingCircuit c t) := by
  let k := t/4
  have hk : 0<k := by dsimp [k];omega
  have hr : k<t := by dsimp [k];omega
  have ratio : 2*t≤J*k := (by dsimp [k];omega : 2*t≤100*k).trans (Nat.mul_le_mul_right _ hJ)
  have sub : squareSideTests t k ⊆ openSurroundingCircuit 0 t := by
    intro ω hw
    obtain ⟨C,hC,h⟩ := squareSideTests_surrounds hk hr hw
    exact ⟨⟨C,hC,fun x hx=>⟨(by dsimp [k];omega : t/2≤t-k).trans (h x hx).1,(h x hx).2.1⟩⟩,
      fun x hx=>(h x hx).2.2⟩
  exact ((H.squareSides hm hk hr ratio room).trans (measureReal_mono sub)).trans (move_openSurroundingCircuit p c t)

/-- Every closed shield of scale t≥20, including 20≤t<80, is supplied by
an actual closed annular circuit in the narrower radius t/4. -/
theorem StripWindow.narrowClosed {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m t J : ℕ}
    (H : StripWindow (unitInterval.symm p) q m) (hm : 1≤m) (c : Site)
    (ht : 20≤t) (hJ : 100≤J) (room : 2*(t/4)≤J*m) :
    (q^(2*J+1))^4≤(siteLaw p).real (closedCircuitRSWEvent c t) := by
  have H' := H.open_circuit_small hm c (show 4≤t/4 by omega) hJ room
  rw [←measureReal_closedCircuit p] at H'
  exact H'.trans (measureReal_mono (closedShortcutCircuit_quarter_subset_RSW c t))

/-- Uniform two-color strip inputs at every near-critical l imply all
canonical local tests, including Eq.15, without hidden local geometry. -/
theorem canonicalTests_of_uniform_strips {q b K M : ℝ} {lmin J : ℕ}
    (hq : 0<q) (hq1 : q≤1) (hlmin : 80≤lmin) (hJ : 100≤J)
    (strips : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), lmin≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∃ m : ℕ, 1≤m ∧ 22*l≤J*m ∧ StripWindow p q m ∧ StripWindow (unitInterval.symm p) q m)
    (rect : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), lmin≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p → RectArmPower u l M)
    (upper : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), lmin≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∀ y : Site, ∀ L : ℕ, 0<L → L≤3*l → (siteLaw p).real (fullPlaneArm y L)≤K*(L:ℝ)^(-armExponent))
    (lower : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), lmin≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∀ y : Site, ∀ L : ℕ, 0<L → L≤3*l → b*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm y L)) :
    let a := q^(2*J+1)
    CanonicalWindowTests (a^4) b K M (a^4) (a^4) (a^4) a lmin := by
  intro a
  refine ⟨?_,?_⟩
  · intro k l hl
    exact shieldConfinement_of_rectangle_intersection latticeRectangleCrossingsIntersect (by omega)
  · intro l p hl hNear
    obtain ⟨m,hm,room,red,black⟩:=strips p hl hNear
    have hl80 : 80≤l := hlmin.trans hl
    have hqA : 0≤a := by dsimp [a]; positivity
    have hqA1 : a≤1 := by dsimp [a]; exact pow_le_one₀ hq.le hq1
    have hsmall : a^4≤a := by
      rw [show a^4=a*a^3 by ring]
      exact mul_le_of_le_one_right hqA (pow_le_one₀ hqA hqA1)
    have hb := red.literal_bridges hm (by omega) hJ room
    obtain ⟨hp,hp'⟩ := near_window_bias_le_quarter (by omega) p hNear
    have hClosed (t : ℕ) (ht : 20≤t) (htl : t≤l) (z : Site) : a^4≤(siteLaw p).real (closedCircuitRSWEvent z t) :=
      black.narrowClosed hm z ht hJ ((by omega : 2*(t/4)≤22*l).trans room)
    refine ⟨hp,hp',?_,?_,hsmall.trans hb.2,?_,rect p hl hNear,upper p hl hNear,lower p hl hNear,?_⟩
    · intro j
      change a^4≤(siteLaw p).real (openSurroundingCircuit (shieldCenter l j) l)
      exact red.open_circuit_small hm _ (by omega) hJ ((by omega : 2*l≤22*l).trans room)
    · intro i hi; exact hsmall.trans (hb.1 i hi)
    · intro k i _; exact hsmall.trans (black.literal_closed hm (by omega) hJ room i)
    · intro C
      have Hup (L : ℕ) (hL : 0<L) (hLl : L≤3*l) :
          (siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}≤K*(L:ℝ)^(-armExponent) := by
        rw [←origin_fullPlaneArm_eq_radius hL]
        exact upper p hl hNear 0 L hL hLl
      have Hlo (L : ℕ) (hL : 0<L) (hLl : L≤3*l) :
          b*(L:ℝ)^(-armExponent)≤(siteLaw p).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} := by
        rw [←origin_fullPlaneArm_eq_radius hL]
        exact lower p hl hNear 0 L hL hLl
      refine ⟨⟨fun L hL hLl=>Hup L hL (by omega),fun L hL hLl=>Hlo L hL (by omega),
        fun t ht htl z=>hClosed t ht (by omega) z,?_⟩,fun z=>hClosed l (by omega) le_rfl z,Hup,Hlo (3*l) (by omega) le_rfl⟩
      intro t ht20 ht htl j
      exact red.chosen_reservoirTests hm ht20 ht htl hJ ((by omega : 22*t≤22*l).trans room) C j

/-- The strip-window scale can be selected once for every large near-critical
l, using only two-color RectArmPower at intermediates. -/
theorem positiveRecordInputs_of_two_color_arms {b K M : ℝ} (hb : 0<b) (hK : 0≤K) (hM : 1≤M)
    (l₀ : ℕ)
    (rect : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), l₀≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈betweenCritical p ∪ betweenCritical (unitInterval.symm p) → RectArmPower u l M)
    (upper : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), l₀≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∀ y : Site, ∀ L : ℕ, 0<L → L≤3*l → (siteLaw p).real (fullPlaneArm y L)≤K*(L:ℝ)^(-armExponent))
    (lower : ∀ {l : ℕ} (p : Set.Icc (0:ℝ) 1), l₀≤l → |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1 →
      ∀ y : Site, ∀ L : ℕ, 0<L → L≤3*l → b*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm y L)) :
    PositiveRecordInputs := by
  obtain ⟨δ,q,hδ,hq,_hδB,H⟩ := exists_stripWindow_scale (Λ:=1) (K:=M) (B:=1) (by norm_num) hM (by norm_num)
  let q' := min q 1
  let J := max 100 ⌈44/δ⌉₊
  let lmin := max 80 (max l₀ ⌈2/δ⌉₊)
  let a := q'^(2*J+1)
  have hpq : 0<q' := lt_min hq zero_lt_one
  have hpq1 : q'≤1 := min_le_right _ _
  have ha : 0<a := pow_pos hpq _
  have ha1 : a≤1 := pow_le_one₀ hpq.le hpq1
  have h80 : 80≤lmin := le_max_left _ _
  have h₀ : l₀≤lmin := (le_max_left _ _).trans (le_max_right _ _)
  have hJ : 100≤J := le_max_left _ _
  have hstrips {l : ℕ} (p : Set.Icc (0:ℝ) 1) (hl : lmin≤l) (hNear : |(p:ℝ)-1/2|*(l:ℝ)^(3/4:ℝ)≤1) :
      ∃ m : ℕ, 1≤m ∧ 22*l≤J*m ∧ StripWindow p q' m ∧ StripWindow (unitInterval.symm p) q' m := by
    have hL : 0<l := by omega
    have hR : 2/δ≤(l:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right l₀ ⌈2/δ⌉₊).trans (le_max_right 80 _)).trans hl)
    have h2 : 2≤δ*(l:ℝ) := by have H := (div_le_iff₀ hδ).mp hR; linarith
    let m := ⌊δ*(l:ℝ)⌋₊
    have hm : 1≤m := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
    have hml : δ*(l:ℝ)/2≤(m:ℝ) := by have H : δ*(l:ℝ)<(m:ℝ)+1:=Nat.lt_floor_add_one _; linarith
    have hJδ : 44≤(J:ℝ)*δ := (div_le_iff₀ hδ).mp ((Nat.le_ceil (44/δ)).trans (by exact_mod_cast le_max_right 100 ⌈44/δ⌉₊))
    have hroom : 22*l≤J*m := by
      exact_mod_cast (show 22*(l:ℝ)≤(J:ℝ)*(m:ℝ) from calc
        _ = 44*(l:ℝ)/2 := by ring
        _ ≤ ((J:ℝ)*δ)*(l:ℝ)/2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJδ (by positivity)) (by norm_num)
        _ = (J:ℝ)*(δ*(l:ℝ)/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hml (by positivity))
    have hNear' : |(p:ℝ)-1/2|≤1*(l:ℝ)^(-(3/4:ℝ)) := by
      have T := (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hL) (3/4:ℝ))).mpr hNear
      simpa [Real.rpow_neg (by positivity : 0≤(l:ℝ)),one_div] using T
    have hBlackNear : |((unitInterval.symm p):ℝ)-1/2|≤1*(l:ℝ)^(-(3/4:ℝ)) := by
      rwa [unitInterval.coe_symm_eq,show 1-(p:ℝ)-1/2=-(↑p-1/2) by ring,abs_neg]
    have red := H (show 1≤δ*(l:ℝ) by linarith) hNear' (fun u hu => by simpa using rect p (h₀.trans hl) hNear u (Or.inl hu))
    have black := H (show 1≤δ*(l:ℝ) by linarith) hBlackNear (fun u hu => by simpa using rect p (h₀.trans hl) hNear u (Or.inr hu))
    refine ⟨m,hm,hroom,⟨hpq,fun n hn hnm=>(min_le_left _ _).trans (red.lower n hn hnm)⟩,
       ⟨hpq,fun n hn hnm=>(min_le_left _ _).trans (black.lower n hn hnm)⟩⟩
  have tests := canonicalTests_of_uniform_strips hpq hpq1 h80 hJ hstrips
    (fun p hl hn u hu=>rect p (h₀.trans hl) hn u (Or.inl hu))
    (fun p hl hn=>upper p (h₀.trans hl) hn) (fun p hl hn=>lower p (h₀.trans hl) hn)
  exact positiveRecordInputs_of_window_tests (pow_pos ha 4) (pow_le_one₀ ha.le ha1) hb hK hM
    (pow_pos ha 4) (pow_pos ha 4) (pow_pos ha 4) ha tests

#print axioms StripWindow.narrowClosed
#print axioms canonicalTests_of_uniform_strips
#print axioms positiveRecordInputs_of_two_color_arms
end KiwiLean.R404.Triangular
