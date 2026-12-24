import KiwiLean.R404.ExteriorHarris
import KiwiLean.R404.ExteriorMesh
import KiwiLean.R404.ExteriorSelection
import KiwiLean.R404.GateLongLower

/-! A separated exterior pays for a pivotal centre. The route and
landing costs are independent of both the ambient board size and
the mesh scale. All four-arm and strip estimates are used only at
scales up to the block radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter ArmMenger RectPivotal
open scoped Classical

private theorem mesh_sizes {t k : ℕ} (kp : 1 ≤ k)
    (large : 32 ≤ t/(4096*k)) :
    let h := t/(4096*k)
    804*h ≤ t ∧ 504*h < t/(4*k) ∧ 2*(16*t) ≤ 160*(4096*k)*h ∧
      2*(8*t) ≤ 1024*(4096*k)*(h/32) := by
  let D := 4096*k
  let h := t/D
  have dp : 4096 ≤ D := by unfold D; omega
  have hd : D*h ≤ t := Nat.mul_div_le t D
  have small := (Nat.mul_le_mul_right h dp).trans hd
  have sep : 1024*h ≤ t/(4*k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*k)).mpr
    rw [show 1024*h*(4*k) = D*h by unfold D; ring]
    exact hd
  have h32 : 32 ≤ h := large
  have next : t ≤ D*(h+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div t D
    have := Nat.mod_lt t (by omega : 0 < D)
    dsimp [h]; omega
  have size := next.trans (Nat.mul_le_mul_left D (show h+1 ≤ 2*h by omega))
  have mesh := next.trans (Nat.mul_le_mul_left D (show h+1 ≤ 64*(h/32) by omega))
  rw [mul_left_comm] at size mesh
  refine ⟨show 804*h ≤ t by omega,show 504*h < t/(4*k) by omega,?_,?_⟩
  · change 2*(16*t) ≤ 160*D*h
    rw [mul_assoc]; omega
  change 2*(8*t) ≤ 1024*D*(h/32)
  rw [mul_assoc]; omega

theorem exterior_price_given {k : ℕ} (kp : 1 ≤ k) {a q : ℝ} (ap : 0 < a) (qp : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 32 ≤ t/(4096*k) → ∀ n : ℕ, ∀ z : Site,
      innerBlock n z (16*t+3*t) → ∀ p : Icc (0:ℝ) 1,
      let h := t/(4096*k)
      a ≤ (siteLaw p).real (cross h (34*h) (34*h)) * (h:ℝ)^(5/4:ℝ) →
      StripWindow p q h → StripWindow (unitInterval.symm p) q h →
      c * (siteLaw p).real (exterior n z (16*t) (t/(4*k))) ≤
        (siteLaw p).real {ω | pivotalRect n n z ω} * (t:ℝ)^(5/4:ℝ) := by
  let d' := 4096*k
  let N := 1024*d'
  let G := ((644*d':ℕ):ℝ)^4
  have d1 : 1 ≤ d' := by dsimp [d']; omega
  have gp : 0 < G := by dsimp [G]; positivity
  obtain ⟨f,fp,pay⟩ := strip_inward_price qp (N+1)
  refine ⟨a*f/G,by positivity,?_⟩
  intro t large n z board p h lowerH white black
  let m := t/(4*k)
  obtain ⟨small,sep,size,mesh⟩ := mesh_sizes (t:=t) kp large
  change 804*h ≤ t at small
  have np : 0 < n := by
    have := (board z (by simp [boxAround,latticeDist_self])).2
    omega
  have grow (α : ℝ) (αp : 0 ≤ α) : (h:ℝ)^α ≤ (t:ℝ)^α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show h ≤ t by omega)) αp
  obtain ⟨u,price⟩ := exterior_selection (n:=n) (z:=z) (m:=m) (R:=16*t) (h:=h) p d1
    (by omega) (by omega) size
  have inside {r : ℕ} (le : r ≤ 16*t+3*t) : boxAround z r ⊆ axisRectangle 0 0 n n :=
    fun x hx => (board x ((show latticeDist _ _ ≤ r from hx).trans le)).1
  let E := (siteLaw p).real (exterior n z (16*t) m)
  let C := (siteLaw p).real (cross h (34*h) (34*h))
  let J := (siteLaw p).real (anchored n z (16*t) m h u ∩ centre z h)
  let P := (siteLaw p).real {ω | pivotalRect n n z ω}
  have joint : J*f ≤ P := by
    rcases (anchored n z (16*t) m h u).eq_empty_or_nonempty with none|⟨ω,yes⟩
    · simp [J,none,P,measureReal_nonneg]
    rw [show 16*t = 2*(8*t) by omega] at yes
    have mr : m ≤ 8*t := (Nat.div_le_self _ _).trans (by omega)
    obtain ⟨A⟩ := anchored_curves np (by omega) mr (inside (by omega)) yes
    obtain ⟨route⟩ := A.inward (by omega) (by omega) sep (N:=N) mesh (inside (by omega))
    rw [show 2*(8*t) = 16*t by omega] at route
    exact pay p np (by omega) (by omega) (inside (by omega)) white black route
  have paid : E*C ≤ G*J := price
  change a*f/G * E ≤ P * (t:ℝ)^(5/4:ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ gp]
  calc
    a*f*E = E*a*f := by ring
    _ ≤ E*(C*(t:ℝ)^(5/4:ℝ))*f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerH.trans
        (mul_le_mul_of_nonneg_left (grow _ (by norm_num)) measureReal_nonneg))
        measureReal_nonneg) fp.le
    _ = E*C*(t:ℝ)^(5/4:ℝ)*f := by ring
    _ ≤ G*J*(t:ℝ)^(5/4:ℝ)*f := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right paid (by positivity)) fp.le
    _ = J*f*(t:ℝ)^(5/4:ℝ)*G := by ring
    _ ≤ P*(t:ℝ)^(5/4:ℝ)*G := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right joint (by positivity)) gp.le

theorem exterior_price {d M H : ℝ}
    (prices : CriticalPrices)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (env : Pivotal.CriticalEnvelope M H) {k : ℕ} (kp : 1 ≤ k) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, ∀ z : Site,
      innerBlock n z (16*t+3*t) → ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 →
      (1/2-(p:ℝ)) * (t:ℝ)^(3/4:ℝ) ≤ b →
      c * (siteLaw p).real (exterior n z (16*t) (t/(4*k))) ≤
        (siteLaw p).real {ω | pivotalRect n n z ω} * (t:ℝ)^(5/4:ℝ) := by
  obtain ⟨a,b,ap,bp,lower⟩ := local_long_lower prices dp sharp env
  obtain ⟨e,q,ep,qp,windows⟩ := local_windows prices env
  obtain ⟨c,cp,pay⟩ := exterior_price_given kp ap qp
  let d' := 4096*k
  have d1 : 1 ≤ d' := by dsimp [d']; omega
  obtain ⟨T,fromT⟩ := eventually_atTop.mp lower
  refine ⟨min b e,c,lt_min bp ep,cp,?_⟩
  filter_upwards [eventually_ge_atTop ((T+32)*d')] with t big n z board p pc dose
  let h := t/d'
  have th : T+32 ≤ h := (Nat.le_div_iff_mul_le d1).mpr big
  have large : 32 ≤ h := by omega
  have small : 804*h ≤ t := (mesh_sizes (t:=t) kp large).1
  have grow (α : ℝ) (αp : 0 ≤ α) : (h:ℝ)^α ≤ (t:ℝ)^α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show h ≤ t by omega)) αp
  have spent := (mul_le_mul_of_nonneg_left (grow (3/4) (by norm_num)) (sub_nonneg.mpr pc.le)).trans
    (dose.trans (min_le_left _ _))
  have lowerH := fromT h (by omega) p pc spent
  obtain ⟨white,black⟩ := windows t h (by omega) small p pc (dose.trans (min_le_right _ _))
  exact pay t large n z board p lowerH white black

#print axioms exterior_price_given
#print axioms exterior_price
end KiwiLean.R404.Triangular.Nolin.Gates
