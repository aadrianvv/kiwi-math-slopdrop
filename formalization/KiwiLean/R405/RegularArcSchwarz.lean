import KiwiLean.R405.SchwarzAnalyticTrace
import KiwiLean.R405.SurfaceReflection
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Regular real-analytic oval: complete Schwarz collar
A consolidated native certificate; the component headings locate the ingredients. -/

/-! # One Schwarz function on a neighborhood of the entire real-analytic oval
Local representatives need agree only on the real curve at first. The identity
theorem rules out the closure of every finite pairwise compatibility failure.
The smaller charts have their closures inside the original analytic balls.
Thus intersections far from the oval, including disconnected ones, cause no
implicit gluing assumption. -/
namespace KiwiLean.R405.OvalCertificate
open Set Filter Function Topology Complex Metric
open scoped ComplexConjugate
noncomputable section

theorem finite_schwarz_gluing {ι : Type*} [Finite ι] {C : Set ℂ}
    (hacc : ∀ z∈C, ∃ᶠ w in 𝓝[≠] z, w∈C)
    (V U : ι → Set ℂ) (hV : ∀ i, IsOpen (V i)) (hU : ∀ i, IsOpen (U i))
    (hcl : ∀ i, closure (V i) ⊆ U i) (hcov : C ⊆ ⋃ i, V i)
    (g : ι → ℂ → ℂ) (hg : ∀ i z, z∈U i → AnalyticAt ℂ (g i) z)
    (hv : ∀ i z, z∈U i → z∈C → g i z=conj z) :
    ∃ (W : Set ℂ) (S : ℂ → ℂ), IsOpen W ∧ C ⊆ W ∧
      (∀ z∈W, AnalyticAt ℂ S z) ∧ (∀ z∈C, S z=conj z) := by
  classical
  let bad (i j:ι) := {w : ℂ | w∈V i ∧ w∈V j ∧ g i w≠g j w}
  let B := ⋃ i, ⋃ j, closure (bad i j)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hnB (z:ℂ) (hz:z∈C) : z∉B := by
    intro h
    obtain ⟨i,j,hij⟩ := mem_iUnion₂.mp h
    have hu : z∈U i := hcl i ((closure_mono (show bad i j ⊆ V i from fun _ h => h.1)) hij)
    have hw : z∈U j := hcl j ((closure_mono (show bad i j ⊆ V j from fun _ h => h.2.1)) hij)
    have hneigh : ∀ᶠ w in 𝓝[≠] z, w∈U i ∧ w∈U j :=
      mem_nhdsWithin_of_mem_nhds (inter_mem ((hU i).mem_nhds hu) ((hU j).mem_nhds hw))
    have heq : g i =ᶠ[𝓝 z] g j :=
      ((hg i z hu).frequently_eq_iff_eventually_eq (hg j z hw)).mp
        (((hacc z hz).and_eventually hneigh).mono fun w h =>
          (hv i w h.2.1 h.1).trans (hv j w h.2.2 h.1).symm)
    exact (mem_closure_iff_frequently.mp hij) (heq.mono fun _ eq hbad => hbad.2.2 eq)
  let W := (⋃ i, V i) \ B
  have hw : IsOpen W := (isOpen_iUnion hV).sdiff hB
  have hCW : C ⊆ W := fun z hz => ⟨hcov hz,hnB z hz⟩
  let S (w:ℂ) := if h : ∃ i,w∈V i then g h.choose w else 0
  have hsingle (z:ℂ) (hz:z∈W) (i:ι) (hi:z∈V i) : S z=g i z := by
    have hex : ∃ i,z∈V i := ⟨i,hi⟩
    rw [show S z=(if h : ∃ j,z∈V j then g h.choose z else 0) from rfl,dite_eq_left hex]
    by_contra hne
    exact hz.2 (mem_iUnion₂.mpr ⟨hex.choose,i,
      subset_closure (show z∈bad hex.choose i from ⟨hex.choose_spec,hi,hne⟩)⟩)
  refine ⟨W,S,hw,hCW,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    apply (hg i z (hcl i (subset_closure hi))).congr
    filter_upwards [hw.mem_nhds hz,(hV i).mem_nhds hi] with w hw' hi'
    exact (hsingle w hw' i hi').symm
  · intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hz)
    exact (hsingle z (hCW hz) i hi).trans (hv i z (hcl i (subset_closure hi)) hz)

theorem compact_schwarz_gluing {C : Set ℂ} (hC : IsCompact C)
    (hacc : ∀ z∈C, ∃ᶠ w in 𝓝[≠] z, w∈C)
    (hloc : ∀ x : C, ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
      ∀ᶠ w in 𝓝 (x:ℂ), w∈C → g w=conj w) :
    ∃ (W : Set ℂ) (S : ℂ → ℂ), IsOpen W ∧ C ⊆ W ∧
      (∀ z∈W, AnalyticAt ℂ S z) ∧ (∀ z∈C, S z=conj z) := by
  classical
  choose g hga hgv using hloc
  choose r hr hrg using fun x : C =>
    Metric.mem_nhds_iff.mp ((hga x).eventually_analyticAt.and (hgv x))
  let V (x:C) := ball (x:ℂ) (r x/2)
  have hcov : C ⊆ ⋃ i, V i := fun z hz => mem_iUnion.mpr
    ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr ⟨z,hz⟩))⟩
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover V (fun _ => isOpen_ball) hcov
  let VV (i:s) := V i.val
  let U (i:s) := ball ((i.val:C):ℂ) (r i.val)
  refine finite_schwarz_gluing hacc VV U (fun _ => isOpen_ball) (fun _ => isOpen_ball)
    (fun i => closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self (hr i.val)))) ?_
    (fun i => g i.val) ?_ ?_
  · intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩
  · exact fun i z hz => (hrg i.val hz).1
  · exact fun i z hz => (hrg i.val hz).2

#print axioms compact_schwarz_gluing
end
end KiwiLean.R405.OvalCertificate



/-! # The initial Schwarz collar carries an actual involutive reflection
The function is an ordinary holomorphic Schwarz germ on a neighborhood of each
real arc. Identity on the accumulating real curve proves the square identity in a
whole open collar. Shrinking by the inverse image gives *one* invariant open
neighborhood, not a separately chosen germ at each point. -/
namespace KiwiLean.R405.OvalCertificate
open Set Filter Function Topology Complex
open scoped ComplexConjugate

theorem schwarz_symmetric_collar {C O : Set ℂ} (hO : IsOpen O) (hCO : C ⊆ O)
    {S : ℂ → ℂ} (hS : ∀ x∈C, AnalyticAt ℂ S x)
    (hreal : ∀ x∈C, S x=conj x) (hacc : ∀ x∈C, ∃ᶠ z in 𝓝[≠] x, z∈C) :
    ∃ (U : Set ℂ) (j : U ≃ₜ U), IsOpen U ∧ C ⊆ U ∧ U ⊆ O ∧
      Involutive j ∧ (∀ z : U, (j z:ℂ)=conj (S z)) ∧ (∀ z:U, (z:ℂ)∈C → j z=z) := by
  let r (z:ℂ) := conj (S z)
  have hc (z:ℂ) (hz:z∈C) : r z=z := by simp [r,hreal _ hz]
  have hsq (z:ℂ) (hz:z∈C) : ∀ᶠ w in 𝓝 z, r (r w)=w := by
    have H : AnalyticAt ℂ (mirror S) (S z) := hreal z hz ▸ analytic_mirror (hS z hz)
    change (mirror S) ∘ S =ᶠ[𝓝 z] id
    apply ((H.comp (hS z hz)).frequently_eq_iff_eventually_eq analyticAt_id).mp
    apply (hacc z hz).mono
    intro w hw
    change r (r w)=w
    rw [hc w hw,hc w hw]
  let V := interior {z:ℂ | z∈O ∧ AnalyticAt ℂ S z ∧ r (r z)=z}
  have hVC (z:ℂ) (hz:z∈C) : z∈V := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hO.mem_nhds (hCO hz),(hS z hz).eventually_analyticAt,hsq z hz] with w h1 h2 h3
    exact ⟨h1,h2,h3⟩
  have HV {z:ℂ} (hz:z∈V) : z∈O ∧ AnalyticAt ℂ S z ∧ r (r z)=z :=
    interior_subset (s:={w:ℂ | w∈O ∧ AnalyticAt ℂ S w ∧ r (r w)=w}) hz
  have hcont {z:ℂ} (hz:z∈V) : ContinuousAt r z :=
    Complex.continuous_conj.continuousAt.comp (HV hz).2.1.continuousAt
  let U := V ∩ r ⁻¹' V
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun z hz =>
    inter_mem (isOpen_interior.mem_nhds hz.1) ((hcont hz.1).tendsto (isOpen_interior.mem_nhds hz.2))
  have hmaps : MapsTo r U U := by
    intro z hz
    exact ⟨hz.2,show r (r z)∈V from (HV hz.1).2.2.symm ▸ hz.1⟩
  let k : U → U := fun z => ⟨r z,hmaps z.2⟩
  have hkc : Continuous k := Continuous.subtype_mk ((continuous_iff_continuousAt.mpr fun z =>
    (hcont z.2.1).comp continuous_subtype_val.continuousAt) : Continuous (fun z:U => r z)) _
  have hki : Involutive k := fun z => Subtype.ext (HV z.2.1).2.2
  let J : U ≃ₜ U := { toEquiv := ⟨k,k,hki,hki⟩,continuous_toFun := hkc,continuous_invFun := hkc }
  exact ⟨U,J,hU,fun z hz => ⟨hVC z hz,show r z∈V from by rw [hc z hz]; exact hVC z hz⟩,fun _ hz => (HV hz.1).1,
    hki,fun _ => rfl,fun _ hz => Subtype.ext (hc _ hz)⟩

#print axioms schwarz_symmetric_collar
end KiwiLean.R405.OvalCertificate



/-! # The real structure from a literal nonsingular real-analytic curve
A local complexified real parametrization with nonzero derivative and with the
*actual relative neighborhood filter of the curve* is the usual embedded-arc
condition. It yields the whole invariant open collar without prescribing its
Schwarz function, reflection, or an abstract real structure. -/
namespace KiwiLean.R405.OvalCertificate
open Set Filter Function Topology Complex
open scoped ComplexConjugate
noncomputable section

def RegularRealArc (C : Set ℂ) (z : ℂ) : Prop :=
  ∃ (t : ℝ) (γ : ℂ → ℂ), γ t=z ∧ AnalyticAt ℂ γ t ∧ deriv γ (t:ℂ)≠0 ∧
    Filter.map (fun v : ℝ => γ (v:ℂ)) (𝓝 t)=𝓝[C] z

theorem RegularRealArc.schwarz {C : Set ℂ} {z : ℂ} (h : RegularRealArc C z) :
    (∃ᶠ w in 𝓝[≠] z, w∈C) ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, w∈C → g w=conj w := by
  obtain ⟨t,γ,rfl,hγ,hd,hm⟩ := h
  obtain ⟨g,hg,hgv⟩ := local_schwarz_of_arc hγ hd
  refine ⟨?_,g,hg,?_⟩
  · have hc : ∀ᶠ v : ℝ in 𝓝 t, γ (v:ℂ)∈C := by
      change C ∈ Filter.map (fun v : ℝ => γ (v:ℂ)) (𝓝 t)
      rw [hm]; exact self_mem_nhdsWithin
    let u := hγ.hasStrictDerivAt.localInverse γ (deriv γ t) (t:ℂ) hd
    have hu : ∀ᶠ v : ℝ in 𝓝 t, u (γ (v:ℂ))=(v:ℂ) :=
      (Complex.continuous_ofReal.tendsto t).eventually (hγ.hasStrictDerivAt.eventually_left_inverse hd)
    have ht : Tendsto (fun v : ℝ => γ (v:ℂ)) (𝓝[≠] t) (𝓝[≠] (γ t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(hγ.continuousAt.tendsto.comp (Complex.continuous_ofReal.tendsto t)).mono_left
        nhdsWithin_le_nhds,?_⟩
      filter_upwards [hu.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v hv hne
      exact fun he => hne (Complex.ofReal_injective (hv.symm.trans ((congrArg u he).trans hu.self_of_nhds)))
    exact ht.frequently (hc.filter_mono nhdsWithin_le_nhds).frequently
  · apply eventually_nhdsWithin_iff.mp
    rw [← hm]
    exact hgv

theorem actual_regular_schwarz_collar {C O : Set ℂ} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C ⊆ O) (H : ∀ z∈C, RegularRealArc C z) :
    ∃ (U : Set ℂ) (S : ℂ → ℂ) (r : U ≃ₜ U), IsOpen U ∧ C ⊆ U ∧ U ⊆ O ∧
      (∀ z∈U, AnalyticAt ℂ S z) ∧ Involutive r ∧
      (∀ z:U, (r z:ℂ)=conj (S z)) ∧ (∀ z:U, (z:ℂ)∈C → r z=z) := by
  obtain ⟨W,S,hW,hCW,hS,hreal⟩ := compact_schwarz_gluing hC (fun z hz => (H z hz).schwarz.1)
    (fun z => (H z z.2).schwarz.2)
  obtain ⟨U,r,hU,hCU,hUO,hr,hrS,hfix⟩ := schwarz_symmetric_collar (hW.inter hO)
    (subset_inter hCW hCO) (fun z hz => hS z (hCW hz)) hreal (fun z hz => (H z hz).schwarz.1)
  exact ⟨U,S,r,hU,hCU,fun z hz => (hUO hz).2,fun z hz => hS z (hUO hz).1,hr,hrS,hfix⟩

#print axioms RegularRealArc.schwarz
#print axioms actual_regular_schwarz_collar
end
end KiwiLean.R405.OvalCertificate
