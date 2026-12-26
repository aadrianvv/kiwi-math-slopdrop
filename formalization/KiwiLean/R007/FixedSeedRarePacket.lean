import KiwiLean.R007.FixedSeedGibbsSampler
import KiwiLean.R007.RotatedPhysicalPacket
/-! Genuine rare-event error bill for the very same fixed exponential marks
that are later observed at the entrance. No existential coupling is
reselected when the test, temperature or Gaussian barrier changes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R033
open KiwiLean.R007.Gaussian KiwiLean.R007.BlockFourier KiwiLean.P4a.Isonormal
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def markedSeedCertificate {n : ℕ} (np : 0<n) (h : ℕ → ℝ)
    (hp : ∀ i, 0<h i) (cap : ∀i<n,h i≤1) (g : Fin n→ℝ) (u : unitInterval) :
    (Fin n→ℕ)×ℝ :=
  let v:=markedSeed n np h hp cap g u
  (fun i=>rounded (h i.val) (v.1 i),v.2)

theorem marked_seed_certificate_meas {n : ℕ} (np : 0<n) (h : ℕ→ℝ)
    (hp : ∀i,0<h i) (cap : ∀i<n,h i≤1) :
    Measurable (Function.uncurry (markedSeedCertificate np h hp cap)) := by
  let W:=markedSeed n np h hp cap
  have H:Measurable (Function.uncurry W):=(Classical.choose_spec (permanent_marked_wing n np h hp cap)).1
  apply Measurable.prodMk _ (measurable_snd.comp H)
  exact Measurable.of_eval (fun i=>(measurable_rounded _).comp
    ((measurable_pi_apply i).comp (measurable_fst.comp H)))

theorem marked_seed_relative_bill {S:Type}[MeasurableSpace S](μ ν:Measure S)
    [IsProbabilityMeasure μ][IsFiniteMeasure ν] {n:ℕ}(np:0<n)(h:ℕ→ℝ)
    (hp:∀i,0<h i)(cap:∀i<n,h i≤1)(L:ℕ)(Lp:0<L)
    (g:S→Fin n→ℝ)(G:MeasurePreserving g μ (normalCells (windowVars h hp) n))
    {K:ℝ≥0∞}(kf:K≠⊤)(bill:PacketL2Bill ν μ K):
    WingBound ν K.toReal h hp L (markedSeedCertificate np h hp cap) g:=by
  let W:=markedSeed n np h hp cap
  have whole:=Classical.choose_spec (permanent_marked_wing n np h hp cap)
  have mW:Measurable (Function.uncurry W):=whole.1
  let P:=μ.prod (volume:Measure unitInterval)
  let Q:=ν.prod (volume:Measure unitInterval)
  let z:=fun v:S×unitInterval=>W (g v.1) v.2
  have mz:Measurable z:=mW.comp ((G.measurable.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨_,_,path,moment⟩:=whole.2 μ g G
  have B:PacketL2Bill Q P K:=packet_bill_randomizer bill
  have ac:Q≪P:=packet_bill_abs kf B
  constructor
  · filter_upwards [ac.ae_le path] with w good k
    exact actual_durfee_weighted_error k L n Lp _ _ good.2
  · intro p p0 even y yp
    obtain ⟨H,C⟩:=moment p p0 even
    exact normalized_packet_tail kf B (fun w=>(z w).2) (measurable_snd.comp mz)
      (path.mono (fun _ q=>q.1)) p H C yp

theorem fixed_seed_rotated_packet_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{L n:ℕ}(lp:0<L)(np:0<n)(nl:n≤L)(h:ℕ→ℝ)
      (hp:∀i,0<h i)(cap:∀i<n,h i≤1)(a:Fin n→ℝ)(_a0:∀i,0≤a i)(_a1:∀i,a i≤1)
      {ι:Type}[Countable ι]{T:ℝ}(t k:ι→ℝ)(T1:1≤T)(fin:log ((L:ℝ)+n)≤T)
      (times:∀i,t i∈Set.Icc 0 T)(levels:∀i,0≤k i),
    let w:=dyadicPriceWindow t k lp nl h T1 fin times levels
    let G:=normalCells (windowVars h hp) n
    ∀e:Bool,WingBound (((w.kept J).prod G).prod G) (P.real (w.accept J)*C)
      h hp L (markedSeedCertificate np h hp cap) (fun z=>wingSide e (reserveDecode a z)):=by
  obtain ⟨C,cfin,price⟩:=single_price_window law
  refine ⟨C.toReal,ENNReal.toReal_nonneg,?_⟩
  intro L n lp np nl h hp cap a a0 a1 ι _ T t k T1 fin times levels w G e
  have mp:Measurable (w.packet J):=Measurable.of_eval (fun i=>eval_meas J _)
  let _ : IsProbabilityMeasure (w.law J):=(Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 inferInstance
  let _ : IsFiniteMeasure (w.kept J):=by unfold PriceWindow.kept;infer_instance
  let _ : IsProbabilityMeasure G:=by dsimp only [G,normalCells];infer_instance
  let μ:=((w.law J).prod G).prod G
  let ν:=((w.kept J).prod G).prod G
  have E:MeasurePreserving (reserveDecode a) μ (G.prod G):=
    rotated_cell_wings law t k lp nl h hp a a0 a1 T1 fin times levels
  have g:MeasurePreserving (fun z=>wingSide e (reserveDecode a z)) μ G:=by
    cases e
    · exact measurePreserving_fst.comp E
    · exact measurePreserving_snd.comp E
  have B:PacketL2Bill ν μ (P (w.accept J)*C):=packet_bill_randomizer (packet_bill_randomizer (price w))
  simpa only [Measure.real,ENNReal.toReal_mul] using
    (marked_seed_relative_bill μ ν np h hp cap L lp _ g (ENNReal.mul_ne_top (measure_ne_top P _) cfin) B)

#print axioms fixed_seed_rotated_packet_price
end KiwiLean.R007.BlockApprox
