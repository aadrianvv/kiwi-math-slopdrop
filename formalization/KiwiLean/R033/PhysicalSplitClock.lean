import KiwiLean.R033.ClockCutProfiles
import KiwiLean.R033.PhysicalSmoothWindow
import KiwiLean.R033.PulseSmoothLoad
import KiwiLean.R033.BrownianHeight
/-! Construct both halves of a genuine Kac window on its original white
noise and price their opposite-side tails, simultaneously for every t.
A possibly cropped final physical block is retained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def cutClock (i:ℕ):ℝ:=log (actualStart i)
def physicalHalfRead (F:FBM (1/2))(H:ℕ)(e:ℕ→F.Ω)(s:ℝ)(high:Bool):ℝ→ℝ:=
  splitRead (range (prefixCover H)) cutClock (fun i=>ordinaryRefPulse F i ((H:ℝ)+2) (e i)) s high
def physicalCutHeight (F:FBM (1/2))(H:ℕ)(e:ℕ→F.Ω)(s:ℝ):ℝ:=
  cutHeight (range (prefixCover H)) cutClock (fun i=>sqrt 2*blockHeight F (actualStart i) (e i)) s

theorem actual_cut_profile (F:FBM (1/2)){h i:ℕ}(hi:i<prefixCover h)(z:F.Ω)(t:ℝ):
    |ordinaryRefPulse F i ((h:ℝ)+2) z t|≤sqrt 2*blockHeight F (actualStart i) z*blockProfile (cutClock i) t:=by
  let q:=actualStart i
  let b:=min ((h:ℝ)+2) (q+2*((2^i:ℕ):ℝ))
  have p:q<((h:ℝ)+2):=actualStart_cover_lt hi
  have ab:q<b:=lt_min p (lt_add_of_pos_right _ (by positivity))
  have cap:b≤q+q:=by
    apply (min_le_right ..).trans_eq
    simp only [q,actualStart,Nat.cast_pow,Nat.cast_ofNat]
  change |clipBrownRead F q b t z|≤_
  rw [clipBrownRead_lt F ab]
  exact clipped_slab_profile F (actualStart_pos i) ab cap t z

theorem physical_split_clock (F:FBM (1/2))(H:ℕ)(e:ℕ→F.Ω)(s:ℝ):
    (∀t,physicalHalfRead F H e s false t + physicalHalfRead F H e s true t=
      ∑i∈range (prefixCover H),ordinaryRefPulse F i ((H:ℝ)+2) (e i) t) ∧
    (∀t,s≤t→|physicalHalfRead F H e s false t|≤physicalCutHeight F H e s*exp (-(t-s)/2)) ∧
    (∀t,t≤s→|physicalHalfRead F H e s true t|≤physicalCutHeight F H e s*exp (-2*(s-t))):=by
  have p(i:ℕ)(_hi:i∈range (prefixCover H)):0≤sqrt 2*blockHeight F (actualStart i) (e i):=
     mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..)
  have B(i:ℕ)(hi:i∈range (prefixCover H)):=actual_cut_profile F (mem_range.mp hi) (e i)
  exact ⟨fun t=>split_read_eq ..,fun t st=>cut_low_decay _ _ _ _ p B s t st,
    fun t ts=>cut_high_decay _ _ _ _ p B s t ts⟩
#print axioms actual_cut_profile
#print axioms physical_split_clock
end KiwiLean.R033
