import KiwiLean.S0009.Ceiling
import KiwiLean.S0009.NearMax
import KiwiLean.S0009.Ready
import KiwiLean.S0009.SoftHit

/-! A pair close in path space and regular in occupation has a
near-favourite of the lattice walk close to the selected continuous
favourite. This transfers both strict one-sided comparisons. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

structure Transfer (n : ℕ) (x u : ℝ) (w : Path) : Prop where
  upper : x < u → w ∈ SoftHit n x
  lower : w ∈ Witness n x → x < u

lemma transfer_of_near {n : ℕ} (p : 0 < n) {x u : ℝ} (xp : 0 < x)
    {w : Path} {z : ℤ} (zp : 0 < visits w n z)
    (bound : ∀ y, (visits w n y:ℝ) ≤ visits w n z + √n/(2*x))
    (above : x < u → x ≤ (z:ℝ)/√n) (below : (z:ℝ)/√n ≤ u+1/x) :
    Transfer n x u w := by
  have P : 0 < √n := by positivity
  refine ⟨fun q => ⟨z,(le_div_iff₀ P).mp (above q),zp,bound⟩,?_⟩
  rintro ⟨⟨a,g⟩,_⟩
  by_contra! h
  have B : (z:ℝ) ≤ x*√n+√n/x := by
    have H := (div_le_iff₀ P).mp below
    rw [add_mul,one_div,inv_mul_eq_div] at H
    linarith [mul_le_mul_of_nonneg_right h P.le]
  have C : (visits w n z:ℝ)+⌊√n/x⌋₊+1 ≤ visits w n a := by
    exact_mod_cast Nat.succ_le_of_lt (g z B)
  have D : √n/(2*x) ≤ √n/x :=
    div_le_div_of_nonneg_left P.le xp (by linarith)
  linarith [bound a,Nat.lt_floor_add_one (√n/x)]

lemma Tracked.transfer {w : Path} {n K : ℕ} (p : 0 < n) (kp : 0 < K)
    {f L : ℝ → ℝ} {ε δ A x u : ℝ} (h : Tracked w n f ε)
    (D : Density f L) (fave : ∀ y, L y ≤ L u) (r : Ready f L u x A K)
    (xp : 0 < x) (a : A = 18*x) (l : 2*x ≤ K) (m : A ≤ √n)
    (dp : 0 < δ) (stable : Stable n K A δ K w)
    (ep : 0 < ε) (e1 : ε ≤ 1) (e2 : ε ≤ 1/(K:ℝ))
    (e3 : 2*ε*K < δ) (e4 : 3*ε*K < 1/(K:ℝ)) (e5 : 1 ≤ ε*√n) :
    Transfer n x u w := by
  have ap : 0 < A := by linarith
  obtain ⟨z,⟨g,b⟩,c,B⟩ := h.high_near p D ap (by positivity) r.broad ep e5 r.cap
    e4 (D.positive fave)
  refine transfer_of_near p xp (c.trans_le (count_visit w n z).1) ?_ ?_ ?_
  · intro y
    have H := h.ceiling p r.bounded D fave ap dp ep e1 r.cap e3 stable y
    have Y : (visits w n y:ℝ) ≤ gridCount w n y+1 := by exact_mod_cast (count_visit w n y).2
    have Z : (gridCount w n z:ℝ) ≤ visits w n z := by exact_mod_cast (count_visit w n z).1
    apply le_of_mul_le_mul_left _ ap
    rw [mul_add,show A*(√n/(2*x)) = 9*√n by rw [a];field_simp;ring]
    linarith [mul_le_mul_of_nonneg_left Y ap.le,mul_le_mul_of_nonneg_left Z ap.le]
  · intro q
    linarith [r.margin q]
  have T : 2/(K:ℝ) ≤ 1/x := by
    rw [div_le_div_iff₀ (by positivity) xp]
    linarith
  rw [show 2/(K:ℝ) = 1/K+1/K by ring] at T
  linarith

end KiwiLean.S0009
