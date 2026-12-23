import KiwiLean.R404.Dec23GradedDepthWitness
import KiwiLean.R404.Dec23AnnularBandPlacement
import KiwiLean.R404.Dec23PositiveGatePowers
import KiwiLean.R404.Dec23TwoWallGeometrySum
/-! Multiplicative macroscopic gate prices in the three true spatial regions.
The constants can depend on the arm budget, but not on the site or box. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal RectPivotal GPSLocal ArmScaleCost KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def flagPrice (Q:ShellQuery) (p:Icc (0:ℝ) 1) (x:Site):ℝ:=(siteLaw p).real (shellTimeFlag Q.whites Q.center Q.inner Q.outer x)
def oneGateBudget (K B:ℝ):ℝ:=gradedPrice K B*(K*gateFactor)
def bothGateBudget (K B:ℝ):ℝ:=oneGateBudget K B*(K*gateFactor)

def ThreePrices (Q:ShellQuery) (p:Icc (0:ℝ) 1) (B:ℝ):Prop:=
  ∀x:Site,∀s t:ℕ,2≤s→s≤t→(t:ℝ)≤(Q.outer:ℝ)/2→(siteLaw p).real {w|ThreeAnnulus w x s t}≤B*((s:ℝ)/t)^(5/16:ℝ)

theorem power_gate_denominator {a t u e:ℝ}(a0:0≤a) (tp:0<t) (up:0<u) (fit:t≤64*u) (en:0≤e) (eh:e≤5/2):
    (a/u)^e≤gateFactor*(a/t)^e:=by
  apply power_le_gateFactor (div_nonneg a0 up.le) (div_nonneg a0 tp.le) _ en eh
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ up tp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left fit a0]

theorem power_gate_numerator {a h T e:ℝ}(a0:0≤a) (hp:0≤h) (tp:0<T) (fit:a≤64*h) (en:0≤e) (eh:e≤5/2):
    (a/T)^e≤gateFactor*(h/T)^e:=by
  apply power_le_gateFactor (div_nonneg a0 tp.le) (div_nonneg hp tp.le) _ en eh
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right fit tp.le

theorem depth_witness_on_board {Q:ShellQuery}{K B:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (tri:ThreePrices Q p B) (v:Board Q.center Q.outer){d h:ℕ}
    (G:DepthGrids d h) (fits:MeetsBoard Q v G):
    ∃L:Set Config, shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val⊆L ∧
       ReadsSites (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) L ∧
       (siteLaw p).real L≤gradedPrice K B*((1+(d:ℝ))^(-(31/32:ℝ))*(1+(h:ℝ))^(-(9/32:ℝ))):=
  true_depth_witness K1 p cp lower v G tri fits.small fits.room fits.apart fits.ports fits.far

theorem depth_eq_outside {c x:Site}{r:ℕ}(hr:r≤latticeDist c x):
    axialWallDepth c x r=1+((latticeDist c x-r:ℕ):ℝ):=by
  have eq:(((latticeDist c x:ℕ):ℤ)-(r:ℤ)).natAbs=latticeDist c x-r:=by
    apply Int.ofNat_inj.mp;rw [Int.natCast_natAbs,abs_of_nonneg (by omega)];omega
  rw [axialWallDepth,eq]

theorem depth_eq_inside {c x:Site}{T:ℕ}(hr:latticeDist c x≤T):
    axialWallDepth c x T=1+((T-latticeDist c x:ℕ):ℝ):=by
  have eq:(((latticeDist c x:ℕ):ℤ)-(T:ℤ)).natAbs=T-latticeDist c x:=by
    apply Int.ofNat_inj.mp;rw [Int.natCast_natAbs,abs_of_nonpos (by omega)];omega
  rw [axialWallDepth,eq]

theorem actual_inner_site {Q:ShellQuery}{K B:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (tri:ThreePrices Q p B) (v:Board Q.center Q.outer)
    (wide:64*Q.inner≤Q.outer) (wall:Q.inner≤latticeDist Q.center v.val) (near:latticeDist Q.center v.val≤2*Q.inner):
    flagPrice Q p v.val≤(oneGateBudget K B*((Q.inner:ℝ)/Q.outer)^(freeExponent Q.whites))*
      (axialWallDepth Q.center v.val Q.inner^(-(31/32:ℝ))*axialCornerDepth Q.center v.val Q.inner^(-(9/32:ℝ))):=by
  let d:=latticeDist Q.center v.val
  obtain ⟨G⟩:=depth_grids_exist (depth_le_corner wall)
  obtain ⟨fits,gap⟩:=inner_band_board Q v d rfl wide wall near G
  obtain ⟨L,sub,read,pay⟩:=depth_witness_on_board K1 cp lower tri v G fits
  have q:=Q.pos
  have g:=annular_outer_local_price (b:=true) p (show Q.inner<8*Q.inner by omega) (show 8*Q.inner≤Q.outer by omega) gap
    (E:=shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val) (fun _ hw=>hw.1) sub read
  have f:=smaller_gate_outside cp lower (show Q.inner<8*Q.inner by omega) (show 3<8*Q.inner by omega) (show 8*Q.inner≤Q.outer by omega)
  have ex:=query_exponents Q
  have tp:0<(Q.outer:ℝ):=by exact_mod_cast q.trans_le Q.ordered
  have pow:=power_gate_numerator (a:=((8*Q.inner:ℕ):ℝ)) (h:=(Q.inner:ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) tp
      (by exact_mod_cast (show 8*Q.inner≤64*Q.inner by omega)) ex.2.2.1 ex.2.2.2.1
  have gateCap:=f.trans (mul_le_mul_of_nonneg_left pow (zero_le_one.trans K1))
  apply (g.trans (mul_le_mul pay gateCap measureReal_nonneg (measureReal_nonneg.trans pay))).trans_eq
  rw [depth_eq_outside wall,axialCornerDepth,oneGateBudget]
  ring

theorem actual_outer_site {Q:ShellQuery}{K B:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (tri:ThreePrices Q p B) (v:Board Q.center Q.outer)
    (wide:64*Q.inner≤Q.outer) (near:Q.outer≤3*latticeDist Q.center v.val):
    flagPrice Q p v.val≤(oneGateBudget K B*anchorWeight Q)*
      (axialWallDepth Q.center v.val Q.outer^(-(31/32:ℝ))*axialCornerDepth Q.center v.val Q.outer^(-(9/32:ℝ))):=by
  let d:=latticeDist Q.center v.val
  have dt:d≤Q.outer:=v.property
  obtain ⟨G⟩:=depth_grids_exist (Nat.sub_le Q.outer d)
  obtain ⟨fits,u,gap⟩:=outer_band_board Q v d rfl wide near G
  obtain ⟨L,sub,read,pay⟩:=depth_witness_on_board K1 cp lower tri v G fits
  have q:=Q.pos
  have uT:Q.outer/8<Q.outer:=by omega
  have g:=annular_inner_local_price (b:=true) p u uT gap
    (E:=shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val) (fun _ hw=>hw.1) sub read
  have f:=smaller_gate_inside cp lower u uT
  have ex:=query_exponents Q
  have tp:0<(Q.outer:ℝ):=by exact_mod_cast q.trans_le Q.ordered
  have up:0<((Q.outer/8:ℕ):ℝ):=by exact_mod_cast q.trans_le u
  have pow:=power_gate_denominator (a:=(Q.inner:ℝ)) (Nat.cast_nonneg _) tp up
      (by exact_mod_cast (show Q.outer≤64*(Q.outer/8) by omega)) ex.1 ex.2.1
  have gateCap:=f.trans (mul_le_mul_of_nonneg_left pow (zero_le_one.trans K1))
  have ch:axialCornerDepth Q.center v.val Q.outer≤1+(Q.outer:ℝ):=by
    have hh:=cornerGap_at_most_inner_radius (c:=Q.center) (x:=v.val) (r:=Q.outer) (dt.trans (by omega))
    change 1+((cornerGap Q.center v.val Q.outer:ℕ):ℝ)≤1+(Q.outer:ℝ)
    exact add_le_add_right (by exact_mod_cast hh) _
  have xh:0<axialCornerDepth Q.center v.val Q.outer:=by unfold axialCornerDepth;positivity
  have w:=Real.rpow_le_rpow_of_nonpos xh ch (by norm_num:-(9/32:ℝ)≤0)
  rw [depth_eq_inside dt,anchorWeight,oneGateBudget]
  apply (g.trans (mul_le_mul gateCap pay measureReal_nonneg (measureReal_nonneg.trans gateCap))).trans
  calc _=(gradedPrice K B*(K*gateFactor)*((Q.inner:ℝ)/Q.outer)^(phaseExponent Q.whites Q.inner))*
        ((1+((Q.outer-d:ℕ):ℝ))^(-(31/32:ℝ))*(1+(Q.outer:ℝ))^(-(9/32:ℝ))):=by ring
       _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (by positivity)) (by
         exact mul_nonneg (mul_nonneg (graded_price_nonneg K1) (mul_nonneg (zero_le_one.trans K1) (by unfold gateFactor;positivity))) (Real.rpow_nonneg (by positivity) _))

#print axioms actual_inner_site
#print axioms actual_outer_site
end KiwiLean.R404.Triangular.ArmMenger