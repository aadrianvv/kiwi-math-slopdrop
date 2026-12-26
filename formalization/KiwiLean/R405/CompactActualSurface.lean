import KiwiLean.R405.CompactSchwarzAlgebraic
import KiwiLean.R405.ForwardStageDynamics

/-! # On the actual compact forward germ surface the original Schwarz curve is algebraic
A parameter chart is chosen directly from one original forward sheet at each
point. It may be arbitrarily ramified. The first projection's genuine finite
fibers give its isolated return, and both spherical reads come from that very
sheet; no Riemann surface chart, genuine uniformization, algebraic dependence,
or abstract normalization is required for this compact branch. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex CompactCertificate
open scoped OnePoint ComplexConjugate

theorem compact_actual_stage_schwarz_algebraic {U A : Type*} [TopologicalSpace U] [T1Space U]
    (P : ℕ → U → OnePoint ℂ × OnePoint ℂ) (hP : ∀ n, Continuous (P n))
    [T1Space (StageSurface P)] [CompactSpace (StageSurface P)] [ConnectedSpace (StageSurface P)]
    (hop : IsOpenMap (Quotient.mk (Setoid.ker (fun w : Σ _ : ℕ,U => Filter.map (stageTrace P) (𝓝 w)))))
    (p : U → ℂ → U) (pc : ∀ u,p u 0=u) (pn : ∀ u,Filter.map (p u) (𝓝 0)=𝓝 u)
    (pr : ∀ u,∀ᶠ t in 𝓝[≠] (0:ℂ),p u t≠u)
    (pF : ∀ n u,SphereHolRead (fun t => (P n (p u t)).1))
    (pG : ∀ n u,SphereHolRead (fun t => (P n (p u t)).2))
    (pfin : ∀ n w, ((fun u => (P n u).1) ⁻¹' {w}).Finite)
    (s : A → U) (v : A → ℂ) (hN : ∃ a b,v a≠v b)
    (htrace : ∀ a,P 0 (s a)=((v a:OnePoint ℂ),((conj (v a):ℂ):OnePoint ℂ))) :
    ∃ B : MvPolynomial (Fin 2) ℝ,B≠0 ∧ ∀ a,MvPolynomial.eval ![(v a).re,(v a).im] B=0 := by
  classical
  let V := surfaceValue P hP
  have hcV : Continuous V := surfaceValue_continuous P hP
  have raw (w:StageSurface P) : ∃ (n:ℕ) (u:U),stagePoint P n u=w := by
    induction w using Quotient.inductionOn' with | _ z => exact ⟨z.1,z.2,rfl⟩
  choose n u H using raw
  let L (w:StageSurface P) (t:ℂ) := stagePoint P (n w) (p (u w) t)
  have L0 (w:StageSurface P) : L w 0=w := by simp only [L,pc,H]
  have LN (w:StageSurface P) : Filter.map (L w) (𝓝 0)=𝓝 w := by
    let q := Quotient.mk (Setoid.ker (fun w : Σ _ : ℕ,U => Filter.map (stageTrace P) (𝓝 w)))
    have hq : Continuous q := continuous_quotient_mk'
    have hsym := isOpenMap_sigmaMk (σ:=fun _:ℕ => U) (i:=n w)
    have hmap := hop.comp hsym
    have hc := hq.comp (continuous_sigmaMk (σ:=fun _:ℕ => U) (i:=n w))
    change Filter.map ((q ∘ Sigma.mk (n w)) ∘ p (u w)) (𝓝 0)=𝓝 w
    rw [← Filter.map_map,pn,hmap.map_nhds_eq hc.continuousAt]
    exact congrArg nhds (H w)
  have LR (w:StageSurface P) : ∀ᶠ t in 𝓝[≠] (0:ℂ),L w t≠w := by
    let S := (fun z => (P (n w) z).1) ⁻¹' {(P (n w) (u w)).1}
    have hS : S.Finite := pfin _ _
    filter_upwards [finite_mark_avoidance hS (pn (u w)) (pr (u w))] with t ht he
    have e := congrArg (fun x => (V x).1) (he.trans (H w).symm)
    exact ht (show (P (n w) (p (u w) t)).1=(P (n w) (u w)).1 from e)
  exact compact_spherical_schwarz_algebraic (fun w => (V w).1) (fun w => (V w).2)
    hcV.fst hcV.snd L L0 LN LR (fun w => pF (n w) (u w)) (fun w => pG (n w) (u w))
    (fun a => stagePoint P 0 (s a)) v hN (fun a => congrArg Prod.fst (htrace a))
    (fun a => congrArg Prod.snd (htrace a))

#print axioms compact_actual_stage_schwarz_algebraic
end KiwiLean.R405
