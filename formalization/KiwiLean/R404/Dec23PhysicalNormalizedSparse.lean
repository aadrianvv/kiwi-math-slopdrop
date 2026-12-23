import KiwiLean.R404.Dec23PhysicalSparseAverage
import KiwiLean.R404.Dec23CoreNormalizedGuard
import KiwiLean.R404.Dec23NormalizedShortCosts
import KiwiLean.R404.Dec23SparseBillAlgebra
import KiwiLean.R404.Dec23SparsePhysicalDeck
/-! An actual normalized root-volume comparison. The cap is one,
independent of mesh and independent of the fine terminal scale. The
ordinary one-arm bound is needed only below the three displayed radii,
and the occupancy contribution is linear in the outer/root area ratio. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal HeavyRim
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

theorem normalized_finite_deck_mean (W:Finset Site)(o:Site){n:ℕ}(np:0<n)
    {R β r K e crop b c:ℝ}{s t M N m P:ℕ}
    (rp:0<R)(size:(n:ℝ)≤β*R)(K0:0≤K)(b0:0≤b)(c0:0≤c)(bn:(M:ℝ)+1≤b*R)(cn:((n/20+N:ℕ):ℝ)+1≤c*R)
    (deck:SparseSiteDeck ι W (reservoirCore o n) o r s M N)(inc:reservoirCore o n⊆W)
    (G:ArmLabels→Site→Prop)(gm:∀z,MeasurableSet {v|G v z})
    (sp:0<s)(st:s≤t)(room:4*(t:ℝ)<r)
    (gate:∀v:ArmLabels,∀y∈W,(v∈siteArmFlag critical r y→G v y) ∧ (G v y→v∈siteArmFlag critical (r/2) y))
    {L:ℝ}(L0:0≤L)(φ:ℝ→ℝ)(zero:φ 0=0)(unit:∀a,0≤φ a ∧ φ a≤1)(lip:∀a b,|φ a-φ b|≤L*|a-b|)
    (large:∀z∈reservoirCore o n,boxAround z P⊆(W:Set Site))(cut:∀j:ℕ,m≤j→φ (R^(-volumeExponent)*(j:ℝ))=0)
    (fits:n/20≤N)
    (sep:∀z∈reservoirCore o n,∀y∈finiteTerminalUnion deck.J deck.Q,3*n≤latticeDist z y)
    (p:Icc (0:ℝ) 1)
    (arms:∀x:Site,∀j:ℕ,0<j→j≤max (3*n) (max M (n/20+N))→(siteLaw p).real (fullPlaneArm x j)≤K*(j:ℝ)^(-armExponent))
    (cropped:R^armExponent*(siteLaw p).real {w|fullStatistic (cropCode m) w≠boxStatistic (cropCode m) P w}≤crop)
    (occ:∀A:Finset Site,R^(-volumeExponent)*(∫v,occupationError A p r s t v ∂shortcutUniformProduct)≤((A.card:ℝ)/R^2)*e):
    let I:=reservoirCore o n;let k:=R^(-volumeExponent)
    let data:=fun v=>trueEdgeData (openSites (shortcutThresholdConfig p v)) W I deck.idx deck.Q (G v) k deck.D
    let Y:=fun v=>min 1 (max 0 (pairAreaProbe deck.far φ (deckPairDiagram deck.D deck.J (data v))))
    |R^armExponent*(∫w,fullStatistic (fun j=>φ (k*(j:ℝ))) w ∂siteLaw p)-(R^2/(I.card:ℝ))*(∫v,Y v ∂shortcutUniformProduct)|≤
      crop+e+2*((400*coreSecondConstant K)*β^(2*volumeExponent-2))+(L/4)*((W.card:ℝ)/(I.card:ℝ))*e+
      L*((armPairConstant K*8)*(b^(2-2*armExponent)+c^(2-2*armExponent))):=by
  intro I k data Y
  have ip:0<(I.card:ℝ):=(sq_pos_of_pos (div_pos (Nat.cast_pos.mpr np) (by norm_num:(0:ℝ)<20))).trans_le (reservoirCore_card_lower _ _)
  have raw:=signed_sparse_one_root_mean W I inc deck.idx deck.Q G gm deck.far deck.J deck.active deck.cover deck.D deck.seen
    sp st room deck.self deck.small gate (Real.rpow_nonneg rp.le _) L0 zero_lt_one zero_lt_one φ unit lip large cut
    deck.farB (fun _ hz=>mem_reservoirCore.mp hz) fits deck.rim zero deck.sep deck.collar (p:=p)
  have coarse:=normalized_guard_price p o np rp size K0 (fun x j jp h=>arms x j jp (h.trans (le_max_left _ _))) _ sep
  have pairs:=both_short_costs I W p M (n/20+N) ip K0 b0 c0 rp bn cn (fun x j jp h=>arms x j jp (h.trans (le_max_right _ _)))
  apply normalize_sparse_five_prices rp ip L0 _ cropped (occ I) (occ W) coarse pairs
  simpa only [one_div_one,one_add_one_eq_two,mul_one] using raw

#print axioms normalized_finite_deck_mean
end KiwiLean.R404.Triangular.RecordCross
end
