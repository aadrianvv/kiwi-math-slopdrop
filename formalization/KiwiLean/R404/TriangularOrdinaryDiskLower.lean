import KiwiLean.R404.TriangularOrdinarySplit

/-!
# A lower bound for a disk arm about a displaced mark

For all 0 < a < b, the estimate holds uniformly once the inner
disk swallows the rounding error. It uses a point test at the
single fixed physical radius 10b; no convergence statement whose
radius depends on R is required.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open MeasureTheory Set Real
noncomputable section

variable {a b c C R K M D : ℝ} {x : Site} {z : PhysicalPlane}
  {p : Icc (0:ℝ) 1}

def diskCoeff (c M : ℝ) := c/2 / ((80:ℝ)^armExponent * sourceCoeff M)

theorem diskCoeff_pos (hc : 0 < c) (env : CriticalEnvelope M D) :
    0 < diskCoeff c M := by
  have pm := env.Mpos
  unfold diskCoeff sourceCoeff
  positivity

theorem disk_lower (env : CriticalEnvelope M D) (hk : 1 ≤ K)
    (ready : Ready p (b*R) K M D)
    (point : c/2 ≤ (10*b*R)^armExponent * euclideanArmProb p (10*b*R))
    (hR : 0 < R) (hx : dist (scaledEquilateral R x) z ≤ C/R)
    (ha : 0 < a) (ab : a < b) (hwide : 16 ≤ a*R) (hc : C ≤ a*R/2) :
    diskCoeff c M * (a/b)^armExponent ≤ (siteLaw p).real (locatedDiskArm R z a b) := by
  let s := ⌊a*R/4⌋₊
  let t := ⌊4*b*R⌋₊
  have hb := ha.trans ab
  have size := mul_lt_mul_of_pos_right ab hR
  have us : (s:ℝ) ≤ a*R/4 := Nat.floor_le (by positivity)
  have ls : a*R/4 < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have ut : (t:ℝ) ≤ 4*b*R := Nat.floor_le (by positivity)
  have lt : 4*b*R < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have st : s ≤ t := by
    exact_mod_cast (show (s:ℝ) ≤ (t:ℝ) by linarith only [size,us,lt,hwide])
  have hs : 2 ≤ s := by exact_mod_cast (show (2:ℝ) ≤ s by linarith only [hwide,ls])
  have hs' : ((s-1:ℕ):ℝ) = (s:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have sp : 0 < ((s-1:ℕ):ℝ) := by rw [hs']; linarith only [hwide,ls]
  have est := (ready.half env hk).full (t := s-1) (by omega)
    (by rw [hs'];linarith only [size,us,hwide])
  have split := point_annulus_split (show 1 ≤ s by omega) st
    (show 2*(t:ℝ) < 10*b*R by linarith only [ut,size,hwide]) p
  have loc := annulus_into_located (a := a) (b := b) (s := s) (t := t) hR hx
    (by linarith only [us,hc]) (by linarith only [size,hc,hwide,lt]) p
  have cost := split.trans (mul_le_mul est loc measureReal_nonneg
    (measureReal_nonneg.trans est))
  have changeScale : (a/b)^armExponent * (10*b*R)^armExponent ≤
      (80:ℝ)^armExponent * ((s-1:ℕ):ℝ)^armExponent := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 80) sp.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num [armExponent])
    rw [show a/b*(10*b*R)=10*a*R by field_simp,hs']
    linarith only [ls,hwide]
  let L := (siteLaw p).real (locatedDiskArm R z a b)
  have nn : 0 ≤ L := measureReal_nonneg
  have pm := env.Mpos
  have ps : 0 < sourceCoeff M := by unfold sourceCoeff; positivity
  have paid := mul_le_mul_of_nonneg_right changeScale
    (show 0 ≤ sourceCoeff M*((s-1:ℕ):ℝ)^(-armExponent)*L by positivity)
  rw [diskCoeff,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (a/b)^armExponent * ((10*b*R)^armExponent *
        (sourceCoeff M*((s-1:ℕ):ℝ)^(-armExponent)*L)) := by
      rw [mul_comm (c/2)]
      exact mul_le_mul_of_nonneg_left (point.trans
        (mul_le_mul_of_nonneg_left cost (by positivity))) (by positivity)
    _ = (a/b)^armExponent * (10*b*R)^armExponent *
        (sourceCoeff M*((s-1:ℕ):ℝ)^(-armExponent)*L) := (mul_assoc _ _ _).symm
    _ ≤ _ := paid.trans (by
      rw [Real.rpow_neg sp.le]
      have pp := Real.rpow_pos_of_pos sp armExponent
      change _ ≤ L * _
      exact le_of_eq (by field_simp))

end
end KiwiLean.R404.Triangular.Pivotal
