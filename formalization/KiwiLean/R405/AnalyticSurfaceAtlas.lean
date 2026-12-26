import KiwiLean.R405.ForwardStageDynamics
import KiwiLean.R405.GeneralPointedGerms
import KiwiLean.R405.RamifiedHolomorphicDescent
import KiwiLean.R405.SchwarzAnalyticTrace
import KiwiLean.R405.SingularGermSeparation
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Strict.Basic

/-! # Actual analytic charts and topology of the pointed germ surface
A consolidated native certificate; the component headings locate the ingredients. -/

/-! # R405: the open quotient of analytic disks by pointed image germs

The copies may have any open parameter domains and may accumulate in the bidisk.
The quotient identifies points by their true images of neighborhood filters and uses
the quotient topology. Openness is proved, not posited. Second countability follows
for a countable family of disks. -/

namespace KiwiLean.R405.AtlasCertificate
open Set Filter Topology

/-- Abstract descent criterion on a disjoint space of parameters. Equal names have
the same nearby name families; thus the projection is open in the quotient topology. -/
theorem observation_quotient_open {X A : Type*} [TopologicalSpace X] (ρ : X → A)
    (h : ∀ x y, ρ x=ρ y → Filter.map ρ (𝓝 x)=Filter.map ρ (𝓝 y)) :
    IsOpenMap (Quotient.mk (Setoid.ker ρ)) := by
  let : Setoid X := Setoid.ker ρ
  let q : X → Quotient (Setoid.ker ρ) := Quotient.mk (Setoid.ker ρ)
  intro U hU
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y,hy,H⟩
  have he : ρ y=ρ x := Quotient.exact H
  have hN : ρ '' U ∈ Filter.map ρ (𝓝 x) := h y x he ▸ Filter.image_mem_map (hU.mem_nhds hy)
  apply Filter.mem_of_superset (Filter.mem_map.mp hN)
  rintro z ⟨w,hw,hρ⟩
  exact ⟨w,hw,Quotient.sound hρ⟩

/-- Declaration of the unglued coordinates on the disjoint union of actual parameter
disks. There is deliberately no assertion of global injectivity or properness. -/
def diskPair {I : Type*} (U : I → Set ℂ) (F G : I → ℂ → ℂ) :
    (Σ i, U i) → ℂ × ℂ := fun z => (F z.1 z.2,G z.1 z.2)

theorem diskPair_read {I : Type*} (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F G : I → ℂ → ℂ) (i : I) (z : U i) :
    imageRead (diskPair U F G) ⟨i,z⟩ = imageRead (fun w : ℂ => (F i w,G i w)) z := by
  unfold imageRead
  rw [← (Topology.IsOpenEmbedding.sigmaMk (σ:=fun i => (U i : Type _)) (i:=i)).map_nhds_eq z,Filter.map_map,
    ← (hU i).isOpenEmbedding_subtypeVal.map_nhds_eq z,Filter.map_map]
  rfl

theorem diskPair_family {I : Type*} (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F G : I → ℂ → ℂ) (i : I) (z : U i) :
    germFamily (diskPair U F G) ⟨i,z⟩ = germFamily (fun w : ℂ => (F i w,G i w)) z := by
  change Filter.map (imageRead (diskPair U F G)) (𝓝 (Sigma.mk i z)) =
    Filter.map (imageRead (fun w : ℂ => (F i w,G i w))) (𝓝 (z : ℂ))
  rw [← (Topology.IsOpenEmbedding.sigmaMk (σ:=fun i => (U i : Type _)) (i:=i)).map_nhds_eq z,Filter.map_map,
    ← (hU i).isOpenEmbedding_subtypeVal.map_nhds_eq z,Filter.map_map]
  apply Filter.map_congr
  exact .of_forall fun w => diskPair_read U hU F G i w

/-- Realization of the manuscript's open quotient map. No local chart transition,
quotient openness or separate-sheet criterion has to be supplied by the caller. -/
theorem analytic_germ_quotient_open {I : Type*} (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F G : I → ℂ → ℂ) (hF : ∀ i z, z∈U i → AnalyticAt ℂ (F i) z)
    (hFn : ∀ i z, z∈U i → ¬(∀ᶠ w in 𝓝 z, F i w=F i z))
    (hG : ∀ i z, z∈U i → AnalyticAt ℂ (G i) z) :
    IsOpenMap (Quotient.mk (Setoid.ker (imageRead (diskPair U F G)))) := by
  apply observation_quotient_open
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  rw [diskPair_read U hU F G i x,diskPair_read U hU F G j y] at he
  change germFamily (diskPair U F G) ⟨i,x⟩ = germFamily (diskPair U F G) ⟨j,y⟩
  rw [diskPair_family U hU F G i x,diskPair_family U hU F G j y]
  exact equal_trace_equal_germFamily_at (hF i x x.2) (hFn i x x.2) (hG i x x.2)
    (hF j y y.2) (hFn j y y.2) (hG j y y.2) he

theorem analytic_germ_quotient_secondCountable {I : Type*} [Countable I]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i)) (F G : I → ℂ → ℂ)
    (hF : ∀ i z, z∈U i → AnalyticAt ℂ (F i) z)
    (hFn : ∀ i z, z∈U i → ¬(∀ᶠ w in 𝓝 z, F i w=F i z))
    (hG : ∀ i z, z∈U i → AnalyticAt ℂ (G i) z) :
    SecondCountableTopology (Quotient (Setoid.ker (imageRead (diskPair U F G)))) :=
  TopologicalSpace.Quotient.secondCountableTopology
    (analytic_germ_quotient_open U hU F G hF hFn hG)

#print axioms analytic_germ_quotient_open
#print axioms analytic_germ_quotient_secondCountable
end KiwiLean.R405.AtlasCertificate



/-! # R405: Hausdorffness for the full countable (or uncountable) image-germ quotient

This uses distinct pointed-branch separation, not a closedness assumption on the
possibly nonclosed union of immersed surfaces in the ambient product. -/

namespace KiwiLean.R405.AtlasCertificate
open Set Filter Topology

theorem different_trace_germFamily_disjoint_at {f g F G : ℂ → ℂ} {x y : ℂ}
    (hf : AnalyticAt ℂ f x) (hfn : ¬(∀ᶠ z in 𝓝 x, f z=f x)) (hg : AnalyticAt ℂ g x)
    (hF : AnalyticAt ℂ F y) (hFn : ¬(∀ᶠ z in 𝓝 y, F z=F y)) (hG : AnalyticAt ℂ G y)
    (hne : imageRead (fun z => (f z,g z)) x ≠ imageRead (fun z => (F z,G z)) y) :
    Disjoint (germFamily (fun z => (f z,g z)) x) (germFamily (fun z => (F z,G z)) y) := by
  let P (z:ℂ) := (f z,g z)
  let Q (z:ℂ) := (F z,G z)
  change imageRead P x ≠ imageRead (fun z => (F z,G z)) y at hne
  by_cases hpt : P x=(F y,G y)
  swap
  · apply germFamily_disjoint_of_values (P:=P) (Q:=Q) _ _ hpt
    · filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with w hw hv
      exact hw.continuousAt.prodMk hv.continuousAt
    · filter_upwards [hF.eventually_analyticAt,hG.eventually_analyticAt] with w hw hv
      exact hw.continuousAt.prodMk hv.continuousAt
  have hval : f x=F y := congrArg Prod.fst hpt
  let T (v:ℂ × ℂ) := (v.1-f x,v.2)
  have hTi : Function.Injective T := by
    intro v w h
    have H : (v.1-f x,v.2)=(w.1-f x,w.2) := h
    have h1 := congrArg (fun t : ℂ × ℂ => t.1) H
    have h2 := congrArg (fun t : ℂ × ℂ => t.2) H
    exact Prod.ext (sub_left_inj.mp h1) h2
  let f1 (w:ℂ) := f (w+x)-f x
  let g1 (w:ℂ) := g (w+x)
  let f2 (w:ℂ) := F (w+y)-f x
  let g2 (w:ℂ) := G (w+y)
  have hzero1 : f1 0=0 := by simp [f1]
  have hzero2 : f2 0=0 := by simp [f2,hval]
  have A1 : AnalyticAt ℂ (fun w : ℂ => f (w+x)) 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+x) (by simpa using hf) (by fun_prop)
  have B1 : AnalyticAt ℂ g1 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+x) (by simpa using hg) (by fun_prop)
  have A2 : AnalyticAt ℂ (fun w : ℂ => F (w+y)) 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+y) (by simpa using hF) (by fun_prop)
  have B2 : AnalyticAt ℂ g2 0 := by
    apply AnalyticAt.comp (f := fun w : ℂ => w+y) (by simpa using hG) (by fun_prop)
  have hn1 : ¬(∀ᶠ z in 𝓝 0, f1 z=0) := by
    intro H
    apply hfn
    have H1 : ∀ᶠ z in Filter.map (·+x) (𝓝 (0:ℂ)), f z=f x := by
      change ∀ᶠ w in 𝓝 (0:ℂ), f (w+x)=f x
      exact H.mono fun _ hw => sub_eq_zero.mp hw
    simpa only [map_add_right_nhds,zero_add] using H1
  have hn2 : ¬(∀ᶠ z in 𝓝 0, f2 z=0) := by
    intro H
    apply hFn
    have H1 : ∀ᶠ z in Filter.map (·+y) (𝓝 (0:ℂ)), F z=F y := by
      change ∀ᶠ w in 𝓝 (0:ℂ), F (w+y)=F y
      exact H.mono fun _ hw => (sub_eq_zero.mp hw).trans hval
    simpa only [map_add_right_nhds,zero_add] using H1
  have hcen : imageRead (fun z => (f1 z,g1 z)) 0 ≠ imageRead (fun z => (f2 z,g2 z)) 0 := by
    intro he
    change imageRead (fun w => (T ∘ P) (w+x)) 0 = imageRead (fun w => (T ∘ Q) (w+y)) 0 at he
    rw [imageRead_translate,imageRead_translate,imageRead_postcomp,imageRead_postcomp] at he
    exact hne ((Filter.map_injective hTi) he)
  have sec := different_trace_germFamily_disjoint (A1.fun_sub analyticAt_const) hzero1 hn1 B1
    (A2.fun_sub analyticAt_const) hzero2 hn2 B2 hcen
  change Disjoint (germFamily (fun w => (T ∘ P) (w+x)) 0)
    (germFamily (fun w => (T ∘ Q) (w+y)) 0) at sec
  rw [germFamily_translate,germFamily_translate,germFamily_postcomp,germFamily_postcomp] at sec
  exact Filter.disjoint_of_map sec

/-- Distinct labels with disjoint local label filters separate in the true quotient topology. -/
theorem observation_quotient_hausdorff {X A : Type*} [TopologicalSpace X] (ρ : X → A)
    (hop : IsOpenMap (Quotient.mk (Setoid.ker ρ)))
    (hdis : ∀ x y, ρ x ≠ ρ y → Disjoint (Filter.map ρ (𝓝 x)) (Filter.map ρ (𝓝 y))) :
    T2Space (Quotient (Setoid.ker ρ)) := by
  let : Setoid X := Setoid.ker ρ
  let q : X → Quotient (Setoid.ker ρ) := Quotient.mk (Setoid.ker ρ)
  let π : Quotient (Setoid.ker ρ) → A := Quotient.lift ρ (fun _ _ h => h)
  apply t2Space_iff_disjoint_nhds.mpr
  intro u v huv
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨y,rfl⟩ := Quotient.exists_rep v
  change Disjoint (𝓝 (q x)) (𝓝 (q y))
  rw [← hop.map_nhds_eq (continuous_quotient_mk'.continuousAt (x:=x)),
    ← hop.map_nhds_eq (continuous_quotient_mk'.continuousAt (x:=y))]
  apply Filter.disjoint_of_map (f:=π)
  rw [Filter.map_map,Filter.map_map]
  apply hdis
  exact fun he => huv (Quotient.sound he)

/-- The genuine analytic-sheet quotient is Hausdorff, including coincident ambient
points and arbitrary accumulation of unrelated sheets. -/
theorem analytic_germ_quotient_hausdorff {I : Type*} (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F G : I → ℂ → ℂ) (hF : ∀ i z, z∈U i → AnalyticAt ℂ (F i) z)
    (hFn : ∀ i z, z∈U i → ¬(∀ᶠ w in 𝓝 z, F i w=F i z))
    (hG : ∀ i z, z∈U i → AnalyticAt ℂ (G i) z) :
    T2Space (Quotient (Setoid.ker (imageRead (diskPair U F G)))) := by
  apply observation_quotient_hausdorff _ (analytic_germ_quotient_open U hU F G hF hFn hG)
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  rw [diskPair_read U hU F G i x,diskPair_read U hU F G j y] at he
  change Disjoint (germFamily (diskPair U F G) ⟨i,x⟩) (germFamily (diskPair U F G) ⟨j,y⟩)
  rw [diskPair_family U hU F G i x,diskPair_family U hU F G j y]
  exact different_trace_germFamily_disjoint_at (hF i x x.2) (hFn i x x.2) (hG i x x.2)
    (hF j y y.2) (hFn j y y.2) (hG j y y.2) he

#print axioms analytic_germ_quotient_hausdorff
end KiwiLean.R405.AtlasCertificate


/-! # R405: working in ambient holomorphic charts, including a pole

The local coordinate on the sphere need have no global injectivity: at the pole,
for instance, it is the inversion chart. The inverse coordinate need agree only
near the two marked parameters. This is enough both for the exact identification
and for disjointness of the entire nearby families in the original target. -/
namespace KiwiLean.R405.AtlasCertificate
open Set Filter Topology Function

theorem germFamily_congr {X Y : Type*} [TopologicalSpace X] {P Q : X → Y} {x : X}
    (h : P =ᶠ[𝓝 x] Q) : germFamily P x = germFamily Q x := by
  apply Filter.map_congr
  exact h.eventuallyEq_nhds.mono fun _ hw => Filter.map_congr hw

theorem local_chart_read_back {X Y Z : Type*} [TopologicalSpace X]
    (T : Y → Z) (S : Z → Y) (P : X → Y) {x : X}
    (h : S ∘ T ∘ P =ᶠ[𝓝 x] P) :
    Filter.map S (imageRead (T ∘ P) x) = imageRead P x := by
  rw [← imageRead_postcomp]
  exact Filter.map_congr h

theorem local_chart_family_back {X Y Z : Type*} [TopologicalSpace X]
    (T : Y → Z) (S : Z → Y) (P : X → Y) {x : X}
    (h : S ∘ T ∘ P =ᶠ[𝓝 x] P) :
    Filter.map (Filter.map S) (germFamily (T ∘ P) x) = germFamily P x := by
  rw [← germFamily_postcomp]
  exact germFamily_congr h

/-- All analytic work may be done in a common chosen coordinate about the
ambient image of two parameters, even though the inverse is only local. -/
theorem local_chart_branch_dichotomy {Y : Type*} (P Q : ℂ → Y) (T : Y → ℂ × ℂ)
    (S : ℂ × ℂ → Y) {x y : ℂ} (hP : S ∘ T ∘ P =ᶠ[𝓝 x] P)
    (hQ : S ∘ T ∘ Q =ᶠ[𝓝 y] Q)
    (ha : AnalyticAt ℂ (Prod.fst ∘ T ∘ P) x)
    (hn : ¬(∀ᶠ z in 𝓝 x, (T (P z)).1=(T (P x)).1))
    (hb : AnalyticAt ℂ (Prod.snd ∘ T ∘ P) x)
    (hc : AnalyticAt ℂ (Prod.fst ∘ T ∘ Q) y)
    (hm : ¬(∀ᶠ z in 𝓝 y, (T (Q z)).1=(T (Q y)).1))
    (hd : AnalyticAt ℂ (Prod.snd ∘ T ∘ Q) y) :
    (imageRead P x=imageRead Q y → germFamily P x=germFamily Q y) ∧
    (imageRead P x≠imageRead Q y → Disjoint (germFamily P x) (germFamily Q y)) := by
  constructor
  · intro eq
    have H : imageRead (T ∘ P) x=imageRead (T ∘ Q) y := by
      rw [imageRead_postcomp,imageRead_postcomp,eq]
    have K : germFamily (T ∘ P) x=germFamily (T ∘ Q) y :=
      equal_trace_equal_germFamily_at ha hn hb hc hm hd H
    rw [← local_chart_family_back T S P hP,← local_chart_family_back T S Q hQ,K]
  · intro ne
    have H : imageRead (T ∘ P) x≠imageRead (T ∘ Q) y := fun eq => ne (by
      rw [← local_chart_read_back T S P hP,← local_chart_read_back T S Q hQ,eq])
    have K : Disjoint (germFamily (T ∘ P) x) (germFamily (T ∘ Q) y) :=
      different_trace_germFamily_disjoint_at ha hn hb hc hm hd H
    rw [germFamily_postcomp,germFamily_postcomp] at K
    exact Filter.disjoint_of_map K

#print axioms local_chart_branch_dichotomy
end KiwiLean.R405.AtlasCertificate


/-! # R405: primitive parameter fibers and the quotient coordinate

This does not assume the sheet map is an embedding. The local parameter d can be a
branched power. It is the *reduced* disk image, after identification by true germ
equality, that provides an open quotient chart. -/

namespace KiwiLean.R405.AtlasCertificate
open Set Filter Topology

/-- Two open continuous maps with exactly the same fibers supply a homeomorphism
between their open ranges, with no global injectivity or properness assumption. -/
theorem chart_of_same_fibers {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (p : X → Y) (d : X → Z) (hp : Continuous p) (hpo : IsOpenMap p)
    (hd : Continuous d) (hdo : IsOpenMap d) (hk : ∀ x y, p x=p y ↔ d x=d y) :
    Nonempty (range p ≃ₜ range d) := by
  have he : Setoid.ker p = Setoid.ker d := Setoid.ext hk
  let transport {r s : Setoid X} (h : r=s) : Quotient r ≃ₜ Quotient s := by
    cases h; exact Homeomorph.refl _
  exact ⟨(Homeomorph.quotientKerEquivRange (hpo.isStrictMap hp)).symm.trans
    ((transport he).trans (Homeomorph.quotientKerEquivRange (hdo.isStrictMap hd)))⟩

/-- In a sufficiently small actual neighborhood, equality of pointed germs is
*exactly* equality under an open holomorphic normalized-parameter map. -/
theorem analytic_pair_local_fibers {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0=0) (hnc : ¬(∀ᶠ z in 𝓝 0, f z=0)) (hg : AnalyticAt ℂ g 0) :
    ∃ (d : ℂ → ℂ) (U : Set ℂ), d 0=0 ∧ IsOpen U ∧ 0∈U ∧
      (∀ z∈U, AnalyticAt ℂ d z ∧ Filter.map d (𝓝 z)=𝓝 (d z)) ∧
      (∀ z∈U, ∀ w∈U, imageRead (fun t => (f t,g t)) z = imageRead (fun t => (f t,g t)) w ↔
        d z=d w) := by
  obtain ⟨b,l,u,_,G,hb,_,hu,_,hu0,_,hud,_,_,hG,hpair,⟨r,hr,hinj⟩⟩ :=
    normalize_analytic_pair hf hf0 hnc hg
  let d (z:ℂ) := (u z)^b
  let R (s:ℂ) := (s^l,G s)
  let P (z:ℂ) := (f z,g z)
  have he : P =ᶠ[𝓝 0] R ∘ d := hpair
  have hd0 : d 0=0 := by simp [d,hu0,zero_pow hb.ne']
  have hd : AnalyticAt ℂ d 0 := hu.pow b
  have ht : Tendsto d (𝓝 0) (𝓝 0) := by simpa only [hd0] using hd.continuousAt.tendsto
  have ho : ∀ᶠ z in 𝓝 (0:ℂ), Filter.map d (𝓝 z) = 𝓝 (d z) := normalized_parameter_open hb hu hud
  have hall : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ d z ∧ Filter.map d (𝓝 z)=𝓝 (d z) ∧
      d z∈Metric.ball 0 r ∧ ContinuousAt R (d z) ∧ imageRead P z=imageRead R (d z) := by
    filter_upwards [hd.eventually_analyticAt,ho,ht (Metric.ball_mem_nhds _ hr),
      ht.eventually hG.eventually_analyticAt,he.eventuallyEq_nhds] with z h1 h2 h3 h4 h5
    refine ⟨h1,h2,h3,(by fun_prop : ContinuousAt (fun t : ℂ => t^l) (d z)).prodMk h4.continuousAt,?_⟩
    change Filter.map P (𝓝 z)=Filter.map R (𝓝 (d z))
    rw [Filter.map_congr h5,←Filter.map_map,h2]
  obtain ⟨U,hU,hUo,h0⟩ := eventually_nhds_iff.mp hall
  refine ⟨d,U,hd0,hUo,h0,fun _ hz => ⟨(hU _ hz).1,(hU _ hz).2.1⟩,?_⟩
  intro z hz w hw
  obtain ⟨_,_,hzR,hzc,hzg⟩ := hU _ hz
  obtain ⟨_,_,hwR,hwc,hwg⟩ := hU _ hw
  change imageRead P z=imageRead P w ↔ d z=d w
  rw [hzg,hwg]
  exact ⟨fun h => hinj hzR hwR (imageRead_eq_forces_value (P:=R) (Q:=R) hzc hwc h), fun h => congrArg (imageRead R) h⟩

#print axioms analytic_pair_local_fibers
end KiwiLean.R405.AtlasCertificate


/-! # Holomorphic tests agree across genuinely identical singular image germs
Here a test is an arbitrary function on pointed image filters. Analyticity on
one parametrizing sheet is equivalent to analyticity on any other sheet which
names the same point. No matching regular tangent or unramified parametrization
is assumed. Thus a coordinate read on its own patch supplies genuine analytic
transitions on the whole germ surface. -/
namespace KiwiLean.R405.AtlasCertificate
open Set Filter Function Topology Complex

theorem imageRead_factor_near {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {x:A} {P:A→Z} {R:B→Z} {d:A→B} (he : P =ᶠ[𝓝 x] R ∘ d)
    (ho : ∀ᶠ z in 𝓝 x, Filter.map d (𝓝 z)=𝓝 (d z)) :
    imageRead P =ᶠ[𝓝 x] imageRead R ∘ d := by
  filter_upwards [he.eventuallyEq_nhds,ho] with z h h'
  change Filter.map P (𝓝 z)=Filter.map R (𝓝 (d z))
  rw [Filter.map_congr h,← Filter.map_map,h']

theorem analytic_test_factor {P R : ℂ → ℂ × ℂ} {b : ℕ} {u : ℂ → ℂ}
    (hb : 0<b) (hu : AnalyticAt ℂ u 0) (hud : deriv u 0≠0) (hu0 : u 0=0)
    (he : P =ᶠ[𝓝 0] R ∘ (fun z : ℂ => (u z)^b)) (T : Filter (ℂ × ℂ) → ℂ) :
    AnalyticAt ℂ (T ∘ imageRead P) 0 ↔ AnalyticAt ℂ (T ∘ imageRead R) 0 := by
  let d (z:ℂ) := (u z)^b
  have hd0 : d 0=0 := by simp [d,hu0,zero_pow hb.ne']
  have Hd : AnalyticAt ℂ d 0 := hu.pow b
  have H := imageRead_factor_near he (normalized_parameter_open hb hu hud)
  have ht : T ∘ imageRead P =ᶠ[𝓝 0] (T ∘ imageRead R) ∘ d :=
    H.mono fun _ eq => congrArg T eq
  constructor
  · intro a
    exact analytic_of_ramified_read hb hu hud hu0 (a.congr ht)
  · intro a
    have H' : AnalyticAt ℂ (T ∘ imageRead R) (d 0) := hd0.symm ▸ a
    exact (H'.comp Hd).congr ht.symm

theorem analytic_test_normalization {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hf0 : f 0=0) (hfn : ¬(∀ᶠ z in 𝓝 (0:ℂ), f z=0)) (hg : AnalyticAt ℂ g 0) :
    ∃ (l:ℕ) (Q:ℂ→ℂ), 0<l ∧ AnalyticAt ℂ Q 0 ∧
      (∃ r:ℝ, 0<r ∧ InjOn (fun s:ℂ => (s^l,Q s)) (Metric.ball 0 r)) ∧
      imageRead (fun z => (f z,g z)) 0=traceGerm l Q ∧
      ∀ T : Filter (ℂ × ℂ) → ℂ, AnalyticAt ℂ (T ∘ imageRead (fun z => (f z,g z))) 0 ↔
        AnalyticAt ℂ (T ∘ imageRead (fun z:ℂ => (z^l,Q z))) 0 := by
  obtain ⟨b,l,u,_,Q,hb,hl,hu,_,hu0,_,hud,_,_,hQ,hpair,hi⟩ :=
    normalize_analytic_pair hf hf0 hfn hg
  refine ⟨l,Q,hl,hQ,hi,?_,analytic_test_factor hb hu hud hu0 hpair⟩
  let d (z:ℂ) := (u z)^b
  let R (s:ℂ) := (s^l,Q s)
  have he : (fun z => (f z,g z)) =ᶠ[𝓝 0] R ∘ d := hpair
  change Filter.map _ (𝓝 0)=Filter.map R (𝓝 0)
  rw [Filter.map_congr he,←Filter.map_map,(normalized_parameter_open hb hu hud).self_of_nhds,hu0,zero_pow hb.ne']

theorem same_trace_same_analytic_test {f g F G : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hf0 : f 0=0) (hfn : ¬(∀ᶠ z in 𝓝 (0:ℂ), f z=0))
    (hg : AnalyticAt ℂ g 0) (hF : AnalyticAt ℂ F 0) (hF0 : F 0=0)
    (hFn : ¬(∀ᶠ z in 𝓝 (0:ℂ), F z=0)) (hG : AnalyticAt ℂ G 0)
    (he : imageRead (fun z => (f z,g z)) 0=imageRead (fun z => (F z,G z)) 0)
    (T : Filter (ℂ × ℂ) → ℂ) :
    AnalyticAt ℂ (T ∘ imageRead (fun z => (f z,g z))) 0 ↔
      AnalyticAt ℂ (T ∘ imageRead (fun z => (F z,G z))) 0 := by
  obtain ⟨a,p,ha,hp,⟨r,hr,hpi⟩,hp1,hpT⟩ := analytic_test_normalization hf hf0 hfn hg
  obtain ⟨b,q,hb,hq,⟨s,hs,hqi⟩,hq1,hqT⟩ := analytic_test_normalization hF hF0 hFn hG
  obtain ⟨rfl,ζ,hζ,H⟩ := (traceGerm_eq_iff ha hb hp hq hr hs hpi hqi).mp (hp1.symm.trans (he.trans hq1))
  have hz : ζ ≠ 0 := by rintro rfl; simp [zero_pow ha.ne'] at hζ
  let d (z:ℂ) := ζ*z
  have hd : AnalyticAt ℂ d 0 := by dsimp [d]; fun_prop
  have hdd : deriv d 0≠0 := by simpa [d] using hz
  have hh : (fun z : ℂ => (z^a,p z)) =ᶠ[𝓝 0] (fun w:ℂ => (w^a,q w)) ∘ (fun z => (d z)^1) := by
    filter_upwards [H] with z h
    exact Prod.ext (by simp [d,mul_pow,hζ]) (by simpa [d] using h)
  exact (hpT T).trans ((analytic_test_factor Nat.one_pos hd hdd (by simp [d]) hh T).trans (hqT T).symm)

#print axioms same_trace_same_analytic_test
end KiwiLean.R405.AtlasCertificate



/-! # Explicit quotient coordinate from equality of primitive fibers

An abstract homeomorphism of two range types would not suffice to put the analytic
transition maps on the germ surface. Here we retain the literal value of the
coordinate on every original member of the parameter patch. -/
namespace KiwiLean.R405.AtlasCertificate
open Set Topology

theorem range_chart_with_coordinates {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (p : A → X) (d : A → ℂ) (hp : Continuous p) (hpo : IsOpenMap p)
    (hd : Continuous d) (hdo : IsOpenMap d) (hfib : ∀ a b, p a=p b ↔ d a=d b)
    (w : A) :
    ∃ C : OpenPartialHomeomorph X ℂ, p w∈C.source ∧ C.source=range p ∧ ∀ a, C (p a)=d a := by
  classical
  let e1 := Homeomorph.quotientKerEquivRange (hpo.isStrictMap hp)
  let e2 := Homeomorph.quotientKerEquivRange (hdo.isStrictMap hd)
  let T : Quotient (Setoid.ker p) ≃ₜ Quotient (Setoid.ker d) :=
    { toEquiv := Quotient.congr (Equiv.refl A) hfib
      continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_quotient_mk'
      continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_quotient_mk' }
  let e := e1.symm.trans (T.trans e2)
  have he (a:A) : (e ⟨p a,mem_range_self a⟩:ℂ)=d a := by
    have H : e1 (Quotient.mk _ a)=⟨p a,mem_range_self a⟩ := rfl
    change ((e2 (T (e1.symm ⟨p a,mem_range_self a⟩))) : ℂ)=d a
    rw [← H,e1.symm_apply_apply]
    rfl
  have hpR : IsOpen (range p) := hpo.isOpen_range
  have hdR : IsOpen (range d) := hdo.isOpen_range
  let : Nonempty (range p) := ⟨⟨p w,mem_range_self w⟩⟩
  let L := hpR.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph ((↑):range p→X)
  let D : range p → ℂ := fun z => e z
  have hD : IsOpenEmbedding D := hdR.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let E := hD.toOpenPartialHomeomorph D
  let C := L.symm.trans E
  have hC : C.source=range p := by
    change (L.symm.trans E).source=range p
    rw [OpenPartialHomeomorph.trans_source,show E.source=univ from rfl,preimage_univ,inter_univ]
    change L.target=range p
    rw [show L.target=range ((↑):range p→X) from
      hpR.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_target ((↑):range p→X)]
    exact Subtype.range_val
  refine ⟨C,hC ▸ mem_range_self w,hC,?_⟩
  intro a
  change D (L.symm (p a))=d a
  have H := hpR.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv
    ((↑):range p→X) (x:=⟨p a,mem_range_self a⟩)
  change L.symm (p a)=_ at H
  rw [H]
  exact he a

/-- Produce an actual `ChartedSpace`, retaining a chart about each literal image
point. Compatibility is a separate (analytic) assertion about the chosen atlas. -/
theorem charted_of_local_primitive_ranges {X : Type*} [TopologicalSpace X]
    (H : ∀ x : X, ∃ (V : Set ℂ) (p : V → X) (d : V → ℂ) (w : V),
      p w=x ∧ Continuous p ∧ IsOpenMap p ∧ Continuous d ∧ IsOpenMap d ∧
      (∀ a b, p a=p b ↔ d a=d b)) : Nonempty (ChartedSpace ℂ X) := by
  classical
  have K (x:X) : ∃ C : OpenPartialHomeomorph X ℂ, x∈C.source := by
    obtain ⟨V,p,d,w,hw,hp,hpo,hd,hdo,hf⟩ := H x
    obtain ⟨C,hx,_,_⟩ := range_chart_with_coordinates p d hp hpo hd hdo hf w
    exact ⟨C,hw ▸ hx⟩
  choose C hC using K
  exact ⟨⟨range C,C,hC,fun x => mem_range_self x⟩⟩

#print axioms range_chart_with_coordinates
end KiwiLean.R405.AtlasCertificate


/-! # The whole Schwarz collar and connectedness of its iterated germ surface

The iterate of a parameter need not remain in the collar, only the orbit of the
marked real curve does. At these marks the two pointed germs coincide, including
at critical points. No global embedding of a later sheet is used. -/
namespace KiwiLean.R405.AtlasCertificate
open Set Filter Function Topology
open scoped ComplexConjugate

theorem stagePoint_continuous {X Y : Type*} [TopologicalSpace X] (P : ℕ → X → Y) (j : ℕ) :
    Continuous (stagePoint P j) := continuous_quotient_mk'.comp continuous_sigmaMk

theorem stagePoint_eq_iff {X Y : Type*} [TopologicalSpace X] (P : ℕ → X → Y)
    (i j : ℕ) (u v : X) : stagePoint P i u = stagePoint P j v ↔
      Filter.map (P i) (𝓝 u)=Filter.map (P j) (𝓝 v) := by
  change Quotient.mk _ (Sigma.mk (β:=fun _:ℕ => X) i u) = Quotient.mk _ (Sigma.mk (β:=fun _:ℕ => X) j v) ↔ _
  rw [Quotient.eq]
  change Filter.map (stageTrace P) (𝓝 (Sigma.mk (β:=fun _:ℕ => X) i u)) =
    Filter.map (stageTrace P) (𝓝 (Sigma.mk (β:=fun _:ℕ => X) j v)) ↔ _
  rw [← (Topology.IsOpenEmbedding.sigmaMk (σ:=fun _ : ℕ => X) (i:=i)).map_nhds_eq u,
    ← (Topology.IsOpenEmbedding.sigmaMk (σ:=fun _ : ℕ => X) (i:=j)).map_nhds_eq v, Filter.map_map, Filter.map_map]
  rfl

theorem stageSurface_connected {X Y : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (P : ℕ → X → Y) (ht : ∀ i, ∃ u v, stagePoint P i u=stagePoint P 0 v) :
    ConnectedSpace (StageSurface P) := by
  let V (i : ℕ) := range (stagePoint P i)
  have he : (⋃ i, V i)=univ := by
    apply eq_univ_of_forall
    intro w
    induction w using Quotient.inductionOn' with
    | _ v => exact mem_iUnion.mpr ⟨v.1,v.2,rfl⟩
  apply connectedSpace_iff_univ.mpr
  rw [← he]
  apply IsConnected.iUnion_of_reflTransGen (fun i => isConnected_range (stagePoint_continuous P i))
  intro i j
  obtain ⟨u,v,e⟩ := ht i
  obtain ⟨u',v',e'⟩ := ht j
  apply Relation.ReflTransGen.trans (b:=0)
  · exact .single ⟨stagePoint P i u,⟨u,rfl⟩,⟨v,e.symm⟩⟩
  · exact .single ⟨stagePoint P j u',⟨v',e'.symm⟩,⟨u',rfl⟩⟩

/-- The injectivity of the zeroth sheet is supplemented by its true topology:
the descended first coordinate is a continuous left inverse on the collar. -/
theorem stage_zero_embedding {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] (P : ℕ → X → Y) (hP : ∀ n, Continuous (P n))
    (p : Y → Z) (hp : Continuous p) (e : Topology.IsEmbedding (p ∘ P 0)) :
    Topology.IsEmbedding (stagePoint P 0) := by
  exact Topology.IsEmbedding.of_comp (stagePoint_continuous P 0) (hp.comp (surfaceValue_continuous P hP)) e

/-- The actual maps `P_j` on all copies of an open connected collar. The resulting
germ surface is connected and its copies identify on every point of the real curve
as asserted in (2), not only on a selected periodic orbit. -/
theorem schwarz_collar_connected {U C : Set ℂ} (hU : IsOpen U) (hu : ConnectedSpace U)
    (hC : C.Nonempty) (hCU : C ⊆ U) {f S : ℂ → ℂ}
    (hacc : ∀ z∈C, ∃ᶠ w in 𝓝[≠] z, w∈C) (hmap : MapsTo f C C)
    (href : ∀ z∈C, S z=conj z) (hf : ∀ n z, z∈C → AnalyticAt ℂ (f^[n]) z)
    (hnc : ∀ n z, z∈C → ¬(∀ᶠ w in 𝓝 z, f^[n] w=f^[n] z))
    (hs : ∀ z∈C, AnalyticAt ℂ S z) :
    let P (n : ℕ) (z : U) := (f^[n] z,(mirror f)^[n] (S z))
    ConnectedSpace (StageSurface P) ∧ ∀ n (z:ℂ) (hz:z∈C),
      stagePoint P n ⟨z,hCU hz⟩ = stagePoint P 0 ⟨f^[n] z,hCU (hmap.iterate n hz)⟩ := by
  let : ConnectedSpace U := hu
  let P (n : ℕ) (z : U) := (f^[n] z,(mirror f)^[n] (S z))
  have H (n : ℕ) (z : ℂ) (hz : z∈C) :
      stagePoint P n ⟨z,hCU hz⟩ = stagePoint P 0 ⟨f^[n] z,hCU (hmap.iterate n hz)⟩ := by
    apply (stagePoint_eq_iff P _ _ _ _).mpr
    have H0 := iterated_schwarz_forward_read n hz (hacc z hz) hmap href (hf n z hz) (hnc n z hz) hs
    have H1 : 𝓝 z = Filter.map ((↑) : U → ℂ) (𝓝 (⟨z,hCU hz⟩:U)) :=
      (hU.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨z,hCU hz⟩:U)).symm
    have H2 : 𝓝 (f^[n] z) = Filter.map ((↑) : U → ℂ) (𝓝 (⟨f^[n] z,hCU (hmap.iterate n hz)⟩:U)) :=
      (hU.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨f^[n] z,hCU (hmap.iterate n hz)⟩:U)).symm
    rw [H1,H2,Filter.map_map,Filter.map_map] at H0
    exact H0
  refine ⟨stageSurface_connected P ?_,H⟩
  obtain ⟨z,hz⟩ := hC
  exact fun n => ⟨_,_,H n z hz⟩

#print axioms schwarz_collar_connected
#print axioms stage_zero_embedding
end KiwiLean.R405.AtlasCertificate


/-! # Countable sheet atlases over noncompact bases

For R405 the path cover is over a possibly noncompact surface. Compactness of the
base is unnecessary: the graph of a countable union of discrete sheet families
has countable neighborhoods because an individual sheet is separable. Connectedness
then leaves just one countable graph component. -/
namespace KiwiLean.R405.AtlasCertificate
open Set Topology TopologicalSpace

theorem countable_open_cover_of_countable_intersections {X I : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (U : I → Set X) (ho : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty) (hcov : ∀ x, ∃ i, x∈U i)
    (hrow : ∀ i, {j | (U i ∩ U j).Nonempty}.Countable) : Countable I := by
  classical
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨i₀,_⟩ := hcov x₀
  let V : ℕ → Set I := fun n => Nat.rec {i₀} (fun _ s => ⋃ i∈s, {j | (U i ∩ U j).Nonempty}) n
  have hc : ∀ n, (V n).Countable := by
    intro n; induction n with
    | zero => exact countable_singleton _
    | succ n ih => exact ih.biUnion fun i _ => hrow i
  let R := ⋃ n, V n
  have hR : R.Countable := countable_iUnion hc
  have step {i j : I} (hi : i∈R) (e : (U i ∩ U j).Nonempty) : j∈R := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨n+1,mem_iUnion₂.mpr ⟨i,hn,e⟩⟩
  let T := ⋃ i∈R, U i
  have hO : IsOpen T := isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i
  have hComp : Tᶜ = ⋃ i∈Rᶜ, U i := by
    ext x; constructor
    · intro hx; obtain ⟨j,hj⟩ := hcov x
      exact mem_iUnion₂.mpr ⟨j,fun hjR => hx (mem_iUnion₂.mpr ⟨j,hjR,hj⟩),hj⟩
    · intro hx ht; obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp hx
      obtain ⟨j,hj,hv⟩ := mem_iUnion₂.mp ht
      exact hi (step hj ⟨x,hv,hu⟩)
  have hcT : IsClosed T := isOpen_compl_iff.mp
    (hComp ▸ isOpen_iUnion (fun i => isOpen_iUnion fun _ => ho i))
  have h₀ : i₀∈R := mem_iUnion.mpr ⟨0,mem_singleton _⟩
  have hT : T=univ := IsClopen.eq_univ ⟨hcT,hO⟩
    ((hne i₀).mono fun _ hz => mem_iUnion₂.mpr ⟨i₀,h₀,hz⟩)
  have hfull : R=univ := eq_univ_of_forall (fun i => by
    obtain ⟨z,hz⟩ := hne i
    have H : z∈T := hT ▸ mem_univ z
    obtain ⟨j,hj,hjz⟩ := mem_iUnion₂.mp H
    exact step hj ⟨z,hjz,hz⟩)
  exact countable_univ_iff.mp (hfull ▸ hR)

/-- A disjoint family of open sheets has only countably many members visible
inside one separable chart, even when the total space is not known to be separable. -/
theorem countable_sheets_meeting {X I : Type*} [TopologicalSpace X] (U : Set X)
    [SeparableSpace U] (V : I → Set X) (hV : ∀ i, IsOpen (V i))
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) :
    {i | (U ∩ V i).Nonempty}.Countable := by
  apply Set.PairwiseDisjoint.countable_of_isOpen (s:=fun i => ((↑):U→X) ⁻¹' V i)
  · intro i _ j _ hij; exact (hd hij).preimage _
  · intro i _; exact (hV i).preimage continuous_subtype_val
  · rintro i ⟨x,hx,hv⟩; exact ⟨⟨x,hx⟩,hv⟩

/-- Countably many local trivializing neighborhoods suffice even if a priori their
individual discrete fibers have arbitrary cardinality. -/
theorem secondCountable_of_disjoint_sheet_atlas {X B : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [Countable B] (I : B → Type*) (U : (Σ b, I b) → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) (hc : ∀ x, ∃ i, x∈U i)
    [hsc : ∀ i, SecondCountableTopology (U i)]
    (hpair : ∀ b, Pairwise fun i j : I b => Disjoint (U ⟨b,i⟩) (U ⟨b,j⟩)) :
    SecondCountableTopology X := by
  classical
  have hN (i : Σ b, I b) : {j | (U i ∩ U j).Nonempty}.Countable := by
    let V (b:B) := {j : I b | (U i ∩ U ⟨b,j⟩).Nonempty}
    have hV (b:B) : (V b).Countable :=
      countable_sheets_meeting (U i) (fun j => U ⟨b,j⟩) (fun j => hopen ⟨b,j⟩) (hpair b)
    apply (countable_iUnion (fun b => (hV b).image (Sigma.mk b))).mono
    rintro ⟨b,j⟩ hj
    exact mem_iUnion.mpr ⟨b,j,hj,rfl⟩
  let : Countable (Σ b, I b) := countable_open_cover_of_countable_intersections U hopen hne hc hN
  exact secondCountableTopology_of_countable_cover hopen (eq_univ_of_forall fun x => mem_iUnion.mpr (hc x))

#print axioms secondCountable_of_disjoint_sheet_atlas
end KiwiLean.R405.AtlasCertificate


/-! # Second countability of every connected covering of a second-countable space

In particular the universal cover used in R405 satisfies the countability input of
analytic uniformization even when the image-germ surface is noncompact. No finite
atlas, compact exhaustion of the covering, or countability of the fundamental group
is postulated. -/
namespace KiwiLean.R405.AtlasCertificate
open Set Topology

theorem discrete_sheet_embedding {X I : Type*} [TopologicalSpace X] [TopologicalSpace I]
    [DiscreteTopology I] (j : I) : IsOpenEmbedding (fun x : X => (x,j)) := by
  constructor
  · exact IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id
  · have H : range (fun x : X => (x,j)) = univ ×ˢ {j} := by
      ext z; constructor
      · rintro ⟨x,rfl⟩; exact ⟨mem_univ _,rfl⟩
      · rintro ⟨_,h⟩; exact ⟨z.1,Prod.ext rfl (Eq.symm h)⟩
    rw [H]
    exact isOpen_univ.prod (isOpen_discrete _)

theorem secondCountable_of_connected_covering {X E : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace E] [ConnectedSpace E]
    (p : E → X) (hp : IsCoveringMap p) : SecondCountableTopology E := by
  classical
  choose U hx hU hpre T hpT using fun x : X => (hp x).2
  obtain ⟨B,hBc,hB⟩ := TopologicalSpace.countable_cover_nhds
    (fun x => (hU x).mem_nhds (hx x))
  let : Countable B := hBc.to_subtype
  let I (b:B) := p ⁻¹' {(b:X)}
  let φ (i : Σ b:B, I b) (w : U i.1) : E := ((T i.1).symm (w,i.2)).1
  let V (i : Σ b:B, I b) := range (φ i)
  have he (i : Σ b:B, I b) : IsOpenEmbedding (φ i) := by
    let : DiscreteTopology (I i.1) := (hp i.1).1
    exact (hpre i.1).isOpenEmbedding_subtypeVal.comp ((T i.1).symm.isOpenEmbedding.comp
      (discrete_sheet_embedding i.2))
  have hsc : ∀ i, SecondCountableTopology (V i) := fun i =>
    (he i).isEmbedding.toHomeomorph.symm.secondCountableTopology
  refine @secondCountable_of_disjoint_sheet_atlas E B _ _ _ (fun b => ↥(I b)) V (fun i => (he i).isOpen_range) ?_ ?_ hsc ?_
  · intro i
    exact ⟨_,⟨i.1,hx i.1⟩,rfl⟩
  · intro x
    have H : p x∈⋃ x∈B, U x := hB ▸ mem_univ _
    obtain ⟨b,hb,hw⟩ := mem_iUnion₂.mp H
    let v : p ⁻¹' U b := ⟨x,hw⟩
    exact ⟨⟨⟨b,hb⟩,(T b v).2⟩,(T b v).1,congrArg Subtype.val ((T b).symm_apply_apply v)⟩
  · intro b i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨w,hw⟩ ⟨v,hv⟩
    have H : (T b).symm (w,i)=(T b).symm (v,j) := Subtype.ext (hw.trans hv.symm)
    exact hij (congrArg Prod.snd ((T b).symm.injective H))

#print axioms secondCountable_of_connected_covering
end KiwiLean.R405.AtlasCertificate