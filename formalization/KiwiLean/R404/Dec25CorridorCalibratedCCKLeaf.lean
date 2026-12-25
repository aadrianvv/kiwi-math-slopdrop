import KiwiLean.R404.Dec25CorridorLiteralCCKRoom
import KiwiLean.R404.Dec23GPSManyGateScore
import KiwiLean.R404.Dec25CorridorCommonRoomLimit

/-! Exact CCK leaf test: two separated apertures are reached if and only
if the actual original open configuration has one path. The limit score
is a continuous function of the ordinary unlabelled, cutoff ensemble.
No extra joint convergence of boolean crossing events is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead.CCKRoom
open Set Filter MeasureTheory TopologicalSpace GPSGate
open scoped Topology Classical
variable {E:Type*} [MetricSpace E]

def aperture (f:Bool→E→ℝ) (t:Bool→ℝ) (q:ℝ) (i:Bool) : Set E := {z|f i z<t i+q}

theorem calibrated_leaf (place:Site→E)(W:Set Site)(fw:W.Finite)(d:ℝ)
    (f:Bool→E→ℝ)(fc:∀i,Continuous (f i))(nn:∀i x,0≤f i x)(t:Bool→ℝ)(cap q:ℝ)(bound:q≤cap)
    (apart:∀a∈aperture f t q false,∀b∈aperture f t q true,d≤dist a b) :
    across W (place ⁻¹' aperture f t q false) (place ⁻¹' aperture f t q true) ↔
      manyScore f fc t cap (roomBag place W fw d)<q := by
  rw [literal_ports place W fw d _ _ apart,one_cluster_all f fc nn t cap q bound]
  constructor
  · rintro ⟨V,hV,⟨a,ma,fa⟩,⟨b,mb,fb⟩⟩
    refine ⟨V,hV,?_⟩
    intro i
    cases i
    · exact ⟨a,ma,fa⟩
    · exact ⟨b,mb,fb⟩
  · rintro ⟨V,hV,hits⟩
    obtain ⟨a,ha,fa⟩:=hits false
    obtain ⟨b,hb,fb⟩:=hits true
    exact ⟨V,hV,⟨a,ha,fa⟩,⟨b,hb,fb⟩⟩

theorem crossing_from_CCK {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsFiniteMeasure μ]
    (place:ℕ→Site→E)(W:ℕ→Ω→Set Site)(fw:∀n ω,(W n ω).Finite)(d:ℝ)
    (B:Ω→Compacts (NonemptyCompacts E))
    (cck:TendstoInMeasure μ (fun n ω=>roomBag (place n) (W n ω) (fw n ω) d) atTop B)
    (f:Bool→E→ℝ)(fc:∀i,Continuous (f i))(nn:∀i x,0≤f i x)(t:Bool→ℝ)(cap q:ℝ) (a:ℕ→ℝ)
    (reg:∀ᵐx ∂μ,manyScore f fc t cap (B x)≠q)
    (me:MeasurableSet {x|manyScore f fc t cap (B x)<q})
    (raw:∀n,MeasurableSet {ω|across (W n ω) (place n ⁻¹' aperture f t (a n) false) (place n ⁻¹' aperture f t (a n) true)})
    (sizes:Tendsto a atTop (𝓝 q)) (small:∀ᶠ n in atTop,a n ≤ cap ∧
      ∀x∈aperture f t (a n) false,∀y∈aperture f t (a n) true,d≤dist x y) :
    Tendsto (fun n=>μ.real (GPSRoom.errors
      {ω|across (W n ω) (place n ⁻¹' aperture f t (a n) false) (place n ⁻¹' aperture f t (a n) true)}
      {ω|manyScore f fc t cap (B ω)<q})) atTop (𝓝 0) := by
  apply GPSRoom.one_room μ _ B cck _ (continuous_manyScore f fc t cap) q reg me sizes sizes _ raw
  filter_upwards [small] with n ok ω
  have eq:=calibrated_leaf (place n) (W n ω) (fw n ω) d f fc nn t cap (a n) ok.1 ok.2
  exact ⟨eq.mpr,fun h=>(eq.mp h).le⟩

#print axioms calibrated_leaf
#print axioms crossing_from_CCK
end KiwiLean.R404.Triangular.RimRead.CCKRoom
end
