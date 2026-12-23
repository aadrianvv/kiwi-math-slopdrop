import KiwiLean.R404.Dec23WallGatePrices
import KiwiLean.R404.Dec23AnchoredBulkSummation
/-! Genuine original-site positive changes: both macroscopic gates and the
anchored local four-arm factor survive simultaneously in the middle region.
The bounded central set needs no local path surgery, only the unaffected
outside gate (or has zero influence if it precedes the source boundary). -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal RectPivotal GPSLocal ArmScaleCost KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem actual_middle_site {Q:ShellQuery}{K B:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (tri:ThreePrices Q p B) (v:Board Q.center Q.outer)
    (nonmic:16≤latticeDist Q.center v.val) (away:2*Q.inner<latticeDist Q.center v.val) (outside:3*latticeDist Q.center v.val<Q.outer):
    flagPrice Q p v.val≤bothGateBudget K B*(((Q.inner:ℝ)/shellDistance Q.center v.val)^(phaseExponent Q.whites Q.inner)*
      (shellDistance Q.center v.val)^(-(5/4:ℝ))*(shellDistance Q.center v.val/(Q.outer:ℝ))^(freeExponent Q.whites)):=by
  let d:=latticeDist Q.center v.val
  let D:=shellDistance Q.center v.val
  have Dp:0<D:=by unfold D shellDistance;positivity
  have dp:0<d:=by omega
  have up:0<(d/2:ℕ):=by omega
  have tp:0<(Q.outer:ℝ):=by exact_mod_cast Q.pos.trans_le Q.ordered
  obtain ⟨G⟩:=depth_grids_exist (d:=d) (h:=d) le_rfl
  obtain ⟨fits,ru,ig,og,stop⟩:=middle_band_board Q v d rfl nonmic away outside G
  obtain ⟨L,sub,read,pay⟩:=depth_witness_on_board K1 cp lower tri v G fits
  have eq:(1+(d:ℝ))^(-(31/32:ℝ))*(1+(d:ℝ))^(-(9/32:ℝ))=D^(-(5/4:ℝ)):=by
    change D^(-(31/32:ℝ))*D^(-(9/32:ℝ))=D^(-(5/4:ℝ))
    rw [←Real.rpow_add Dp];norm_num
  rw [eq] at pay
  have uT:d/2<Q.outer:=by omega
  have rs:Q.inner<2*d+1:=by omega
  have g:=annular_gated_local_price (b:=true) p ru uT rs stop ig og
    (E:=shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val) (fun _ hw=>hw.1) sub read
  have inner:=smaller_gate_inside cp lower ru uT
  have outer:=smaller_gate_outside cp lower rs (by omega:3<2*d+1) stop
  have ex:=query_exponents Q
  have du:D≤64*((d/2:ℕ):ℝ):=by
    change 1+(d:ℝ)≤_
    exact_mod_cast (show 1+d≤64*(d/2) by omega)
  have so:((2*d+1:ℕ):ℝ)≤64*D:=by
    change _≤64*(1+(d:ℝ))
    exact_mod_cast (show 2*d+1≤64*(1+d) by omega)
  have first:=inner.trans (mul_le_mul_of_nonneg_left (power_gate_denominator (Nat.cast_nonneg Q.inner) Dp
    (Nat.cast_pos.mpr up) du ex.1 ex.2.1) (zero_le_one.trans K1))
  have last:=outer.trans (mul_le_mul_of_nonneg_left (power_gate_numerator (Nat.cast_nonneg _) Dp.le tp so ex.2.2.1 ex.2.2.2.1) (zero_le_one.trans K1))
  have ini:=mul_le_mul first pay measureReal_nonneg (measureReal_nonneg.trans first)
  apply (g.trans (mul_le_mul ini last measureReal_nonneg ((mul_nonneg measureReal_nonneg measureReal_nonneg).trans ini))).trans_eq
  unfold bothGateBudget oneGateBudget
  dsimp only [D]
  ring

theorem true_microscopic_site {Q:ShellQuery}{K:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (v:Board Q.center Q.outer) (wide:64*Q.inner≤Q.outer)
    (near:latticeDist Q.center v.val≤16):
    flagPrice Q p v.val≤(K*gateFactor)*((Q.inner:ℝ)/Q.outer)^(freeExponent Q.whites):=by
  have rp:0<(Q.inner:ℝ):=by exact_mod_cast Q.pos
  have tp:0<(Q.outer:ℝ):=by exact_mod_cast Q.pos.trans_le Q.ordered
  have k0:=zero_le_one.trans K1
  by_cases wall:Q.inner≤latticeDist Q.center v.val
  · have q:=Q.pos
    have big:32≤Q.outer:=by omega
    have inside:Q.inner<32:=by omega
    have yes : shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val⊆phaseEvent Q.whites Q.center 32 Q.outer:=by
      intro w hw
      exact clip_outer_gate hw.1 inside big (by omega)
    have cap:=smaller_gate_outside cp lower inside (by decide:3<32) big
    have ex:=query_exponents Q
    have coeff:(32:ℝ)≤64*(Q.inner:ℝ):=by exact_mod_cast (show 32≤64*Q.inner by omega)
    have scale:=power_gate_numerator (a:=32) (by norm_num) rp.le tp coeff ex.2.2.1 ex.2.2.2.1
    apply ((measureReal_mono yes (measure_ne_top _ _)).trans cap).trans
    have pwr:=mul_le_mul_of_nonneg_left scale k0
    simpa only [Nat.cast_ofNat,mul_assoc] using pwr
  · have emp:=flag_empty_before_source (T:=Q.outer) (k:=Q.whites) (lt_of_not_ge wall)
    rw [flagPrice,emp,measureReal_empty]
    exact mul_nonneg (mul_nonneg k0 (by unfold gateFactor;positivity)) (Real.rpow_nonneg (div_nonneg rp.le tp.le) _)

#print axioms actual_middle_site
#print axioms true_microscopic_site
end KiwiLean.R404.Triangular.ArmMenger