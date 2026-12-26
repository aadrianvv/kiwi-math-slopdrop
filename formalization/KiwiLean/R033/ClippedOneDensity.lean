import KiwiLean.R033.SelectedPhysicalWindow
import KiwiLean.R033.ClippedSparseDensity
/-! Identical single-channel conditional prices in the exact marked-first
coordinates, including a terminal partial cell and arbitrary holes. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def ClippedOneDom (F:FBM.{0} (1/2))(W:ℝ→F.Ω→ℝ):Prop:=
  ∀{q b:ℝ}(pos:0<q)(bp:0<b),2*q≤b→∀(n:ℕ)(R:PathLaw (windowKernel (cutDyad q b n) b))
      (p:Fin n→Prop)[DecidablePred p](S:Set ℝ),S.Nonempty→(∀x∈S,q≤exp x ∧ exp x≤b)→
      ∀k:ℝ→ℝ,Continuous k→(∀x∈S,0≤k x)→
      ∀v:({i//¬p i}→F.Ω),
        let L:=(Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ
        let V:=Measure.pi fun _:{i//¬p i}=>F.μ
        let A:=selectedKacWindow F pos bp n R p S k
        L.real (Prod.mk v ⁻¹' A)≤(V.prod L).real A*∏i,W (liteStart q i.val.val) (v i)

theorem true_clipped_one_density (F:FBM.{0} (1/2))(chain:WindowChainInput)
    (price:∃K A:ℝ,0≤K ∧ 0<A ∧ FamilySectionInput (1/2) K A)(wt:SparseWeightInput F):
    ∃W:ℝ→F.Ω→ℝ,(∀q,0<q→Measurable (W q) ∧ ∀z,0≤W q z) ∧
       (∀j:ℕ,∃C:ℝ,0<C ∧ ∀q:ℝ,0<q→Integrable (fun z=>W q z^j) F.μ ∧ (∫z,W q z^j ∂F.μ)≤C) ∧ ClippedOneDom F W:=by
  obtain ⟨W,MW,I,D⟩:=clipped_sparse_weighted_density F chain price wt
  refine ⟨W,MW,I,?_⟩
  intro q b aq bp cap n R p dec S ne ran k ck hk v
  have B:=D aq bp cap n R (fun _:Fin n=>F.μ) (fun _=>id) (fun _=>MeasurePreserving.id F.μ) S ne ran k ck hk p v
  have mass:=(selectedKacWindow_law F chain aq bp n R p S ne k ck).2
  dsimp only
  rw [mass]
  exact B
#print axioms true_clipped_one_density
end KiwiLean.R033
