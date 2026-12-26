import KiwiLean.R405.StageCoordinateTransport
import KiwiLean.R405.FiniteEndOmission
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Finite valence of the genuine forward-germ map, including singular targets
A locally reversible ambient chart maps the two actual source filters back,
so its projection is injective on the fiber above any regular target. The
uniform ambient fiber bound extends over singular targets by openness of the
actual stage map itself. This is a relative germ argument, not an assumption
about an abstract normalization or its valence.
-/
namespace KiwiLean.R405
open Set Filter Function Topology
noncomputable section

theorem surfaceAdvance_isOpen {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) (A:Y→Y)
    (step:∀n u,P (n+1) u=A (P n u)) (op:∀n,IsOpenMap (stagePoint P n)) :
    IsOpenMap (surfaceAdvance P A step) := by
  intro V hV
  let G:=surfaceAdvance P A step
  have E:G '' V=⋃n,stagePoint P (n+1) '' ((stagePoint P n) ⁻¹' V) := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩
      induction y using Quotient.inductionOn' with | _ w =>
       obtain ⟨n,u⟩:=w
       exact mem_iUnion.mpr ⟨n,u,hy,rfl⟩
    · intro H
      obtain ⟨n,u,hu,rfl⟩:=mem_iUnion.mp H
      exact ⟨stagePoint P n u,hu,rfl⟩
  rw [E]
  exact isOpen_iUnion fun n=>op _ _ (hV.preimage (continuous_quotient_mk'.comp continuous_sigmaMk))

/-- Each surface filter really converges to the corresponding original point. -/
theorem surfaceFilter_le {D Y:Type*} [TopologicalSpace D] [TopologicalSpace Y] [T2Space Y]
    (P:ℕ→D→Y) (hc:∀n,Continuous (P n)) (x:StageSurface P) :
    surfaceFilter P x≤𝓝 (surfaceValue P hc x) := by
  induction x using Quotient.inductionOn' with | _ w =>
    obtain ⟨n,u⟩:=w
    change surfaceFilter P (stagePoint P n u)≤𝓝 (P n u)
    rw [surfaceFilter_stage]
    exact (hc n).continuousAt

theorem surfaceFilter_advance {D Y:Type*} [TopologicalSpace D] (P:ℕ→D→Y) (A:Y→Y)
    (step:∀n u,P (n+1) u=A (P n u)) (x:StageSurface P) :
    surfaceFilter P (surfaceAdvance P A step x)=Filter.map A (surfaceFilter P x) := by
  induction x using Quotient.inductionOn' with | _ w=>exact stage_read_advance P A step w

/-- Uniform finite fibers on *all* surface points, from ambient generic local
inverse charts only. Cardinal bounds concern distinct inverse points, not
branch multiplicity. -/
theorem actual_quotient_finite_valence {D Y:Type*} [TopologicalSpace D] [TopologicalSpace Y] [T2Space Y]
    (P:ℕ→D→Y) (hc:∀n,Continuous (P n)) [T2Space (StageSurface P)] (A:Y→Y)
    (step:∀n u,P (n+1) u=A (P n u)) (op:∀n,IsOpenMap (stagePoint P n)) (d:ℕ)
    (cover:∀y,(A ⁻¹' {y}).Finite ∧ (A ⁻¹' {y}).ncard≤d)
    (E:Set Y) (generic:Dense ((surfaceValue P hc) ⁻¹' E))
    (inverse:∀y, A y∈E → ∃L:Y→Y,∀ᶠ z in 𝓝 y,L (A z)=z) (x:StageSurface P) :
    ((surfaceAdvance P A step) ⁻¹' {x}).Finite := by
  classical
  let h:=surfaceValue P hc
  let g:=surfaceAdvance P A step
  apply fiberAtMost_finite (d:=d)
  apply finite_valence_of_dense (surfaceAdvance_isOpen P A step op) generic _ x
  intro v hv a eq ia
  let T:=A ⁻¹' {h v}
  have ah (i:Fin (d+1)):A (h (a i))=h v := (surface_semiconj P hc A step (a i)).symm.trans (congrArg h (eq i))
  have distinct:Injective (h ∘ a):=by
    intro i j eij
    have e:h (a i)=h (a j):=eij
    obtain ⟨L,inv⟩:= inverse (h (a i)) (by rw [ah i];exact hv)
    have cancel (t:StageSurface P) (et:h t=h (a i)):
        Filter.map L (surfaceFilter P (g t))=surfaceFilter P t := by
      rw [surfaceFilter_advance,Filter.map_map]
      have i₁:∀ᶠ z in surfaceFilter P t,L (A z)=z :=
        inv.filter_mono (et ▸ surfaceFilter_le P hc t)
      simpa only [Filter.map_id] using Filter.map_congr (show L ∘ A =ᶠ[surfaceFilter P t] id from i₁)
    apply ia
    apply surfaceFilter_injective P
    rw [←cancel (a i) rfl,←cancel (a j) e.symm]
    exact congrArg (fun t=>Filter.map L (surfaceFilter P t)) ((eq i).trans (eq j).symm)
  have bd:=Set.ncard_le_ncard_of_injOn (h ∘ a) (s:=univ) (t:=T) (fun i _=>ah i) distinct.injOn (cover _).1
  have : d+1≤d := by
    calc d+1=(univ:Set (Fin (d+1))).ncard := by simp
         _≤T.ncard := bd
         _≤d := (cover _).2
  omega

#print axioms surfaceAdvance_isOpen
#print axioms actual_quotient_finite_valence
end
end KiwiLean.R405
