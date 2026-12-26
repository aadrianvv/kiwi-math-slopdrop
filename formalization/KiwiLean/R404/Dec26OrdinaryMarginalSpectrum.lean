import KiwiLean.R404.Dec26BufferedRectangleVote
import KiwiLean.R404.Dec26RegularDilationExtension

/-! Marginal spectra of ordinary unmarked rooms. The local left and
right endpoints are closed-hex component read limits only at rational
scales and generic apertures. The extension to other rationals is
order-theoretic and makes *no* assertion about their probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

abbrev RoomProvider {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(F:ℕ→Ω→Config)(Q:Query):=
  ∀(o:ℝ×ℝ)(r:ℝ),1/2<r→OrdinaryRectangle μ F (Dlow Q o r) (Dhigh Q o r) Q.colour

def Admissible (M t r:ℝ):Prop:=1/2<r ∧ 0<M*r+t ∧ M*r+t<1/8
def Sloping (Q:Query)(M:ℝ):Prop:=∀i:Bool,
    (lo (Q.bank i)).1-(mid Q.domain).1<M ∧ (lo (Q.bank i)).2-(mid Q.domain).2<M ∧
    -M<(hi (Q.bank i)).1-(mid Q.domain).1 ∧ -M<(hi (Q.bank i)).2-(mid Q.domain).2

variable {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}{F:ℕ→Ω→Config}{Q:Query}

def localCanonical (P:RoomProvider μ F Q)(M t:ℝ){r:ℝ}(h:Admissible M t r):
    MeshRead Q 0 r (M*r+t):=MeshRead.canonical Q 0 r _ h.2.1 (P 0 r h.1)

theorem sloping_nested (Q:Query)(o:ℝ×ℝ){M t r s:ℝ}(good:Sloping Q M)(rs:r<s)(k:Bool):
    strictBox (Lcorner Q o r (M*r+t) k) (Hcorner Q o r (M*r+t) k)
      (Lcorner Q o s (M*s+t) k) (Hcorner Q o s (M*s+t) k):=
  sloping_box_strict Q o M t r s rs k (good k).1 (good k).2.1 (good k).2.2.1 (good k).2.2.2

theorem admissible_prices [IsProbabilityMeasure μ] (P:RoomProvider μ F Q)(mf:∀n,Measurable (F n))
    (M t:ℝ)(slope:Sloping Q M)
    (reg:∀(r:ℚ)(h:Admissible M t r),∀ᵐx ∂μ,rectScore (centeredLow Q 0 r) (centeredHigh Q 0 r)
      ((P 0 r h.1).list.K x)≠M*(r:ℝ)+t):
    ∃p:ℚ→ℝ,Monotone p ∧ (∀x,0≤p x ∧ p x≤1) ∧ ∀(r:ℚ)(h:Admissible M t r),
      Tendsto (fun n=>μ.real (F n ⁻¹' (localCanonical P M t h).vote n)) atTop (𝓝 (p r)):=by
  let G:Set ℚ:={r|Admissible M t r}
  let A (r:G)(n:ℕ):Set Ω:=F n ⁻¹' (localCanonical P M t r.property).vote n
  have conv (r:G):∃v:ℝ,Tendsto (fun n=>μ.real (A r n)) atTop (𝓝 v):=by
    obtain ⟨_,v,h⟩:=canonical_local_price μ F mf Q 0 _ _ (P 0 r.val r.property.1)
      r.property.1 r.property.2.1 r.property.2.2 (reg r.val r.property)
    exact ⟨v,h⟩
  have nested (r s:G)(rs:r.val<s.val):∀ᶠ n in atTop,A r n⊆A s n:=by
    have H:(r.val:ℝ)<(s.val:ℝ):=by exact_mod_cast rs
    filter_upwards [MeshRead.below (localCanonical P M t r.property) (localCanonical P M t s.property)
      H (sloping_nested Q 0 slope H)] with n fit
    exact preimage_mono fit
  obtain ⟨p,mono,bounds,prices⟩:=rational_lattice_prices μ G A conv nested
  exact ⟨p,mono,bounds,fun r h=>prices ⟨r,h⟩⟩

/-- Countably many useful apertures, each good on every eligible
rational scale, chosen without knowing which common scale will be used. -/
theorem local_spectra [IsProbabilityMeasure μ](P:RoomProvider μ F Q)(mf:∀n,Measurable (F n))
    (M:ℝ)(slope:Sloping Q M):
    ∃(t:RationalInterval→ℝ)(p:RationalInterval→ℚ→ℝ),
    (∀ a h:ℝ,0<h→∃j,0<a+t j ∧ a+t j<h) ∧
    (∀j,Monotone (p j)) ∧ (∀j x,p j x≤1) ∧
    ∀j (r:ℚ)(h:Admissible M (t j) r),
      Tendsto (fun n=>μ.real (F n ⁻¹' (localCanonical P M (t j) h).vote n)) atTop (𝓝 (p j r)):=by
  let T:={r:ℚ // (1/2:ℝ)<(r:ℝ)}
  let Z (r:T)(x:Ω):=rectScore (centeredLow Q 0 (r.val:ℝ)) (centeredHigh Q 0 (r.val:ℝ)) ((P 0 r.val r.property).list.K x)
  have mz(r:T):Measurable (Z r):=(continuous_rectScore ..).measurable.comp (P 0 r.val r.property).list.measurableLimit
  obtain ⟨t,_,regular,dense⟩:=rational_intercepts μ Z mz (fun r=>M*(r.val:ℝ))
  have priceExists (j : RationalInterval) :=admissible_prices P mf M (t j) slope
    (fun r h=>regular j (⟨r,h.1⟩:T))
  choose p mono bd prices using priceExists
  exact ⟨t,p,dense,mono,fun j x=>(bd j x).2,prices⟩

#print axioms admissible_prices
#print axioms local_spectra
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
