import KiwiLean.R400.TraceSixLiftEndpoint
import KiwiLean.R400.OppositePunctureLifting

/-!
# Common λ sheets give the actual lift through the marked disk cover

Lift λ through the comparison covering, starting at its marked sheet.
Each lifted lobe there projects back to a closed lobe in the comparison
source. Uniqueness makes the resulting map on ℍ invariant under the
two deck translations everywhere. Its value on the candidate's marked
sheet is therefore a single base point closing *both* candidate lobes.
This produces the genuine full punctured-disk lift, not just its class.
-/

namespace KiwiLean.R400.TraceSixCoverLift

open Set Function unitInterval UpperHalfPlane
open LambdaCompactReduction ThetaLambdaCovering LambdaWordMonodromy LambdaMarkedTransport
open OppositePairContour OppositePunctureLifting TraceSixLiftEndpoint

noncomputable section

/-- On one preimage of F(0), the lifted puncture paths have the specified
endpoints. The two words need not initially be a basis of the deck group. -/
def HasSheet {a : ℝ} (ha : 0 < a) (fit : 2*a < 1)
    (F : C(Source a, PuncturedPlane)) (u v : Word) : Prop :=
  ∃ τ : Fibre (F (origin ha)),
    (endpoint ((leftLobe ha fit).map F.continuous) τ : ℍ) = wordSL u • (τ : ℍ) ∧
    (endpoint ((rightLobe ha fit).map F.continuous) τ : ℍ) = wordSL v • (τ : ℍ)

section

variable {E : Type*} [TopologicalSpace E] {k : E → PuncturedPlane}

/-- The lift of λ intertwines the actual monodromies. -/
theorem project_endpoint (cov : IsCoveringMap k)
    (P : C(ℍ, E)) (proj : k ∘ P = lambdaMap)
    {x : PuncturedPlane} (p : Path x x) (τ : Fibre x)
    (e : E) (he : k e = x) (start : P τ = e) :
    P (endpoint p τ) = cov.liftPath p e (p.source.trans he.symm) 1 := by
  let L := lambdaMap_isCoveringMap.liftPath p τ (p.source.trans τ.2.symm)
  have projects : k ∘ P.comp L = p := by
    change (k ∘ P) ∘ L = p
    rw [proj]
    exact lambdaMap_isCoveringMap.liftPath_lifts p τ _
  have begins : P.comp L 0 = e := by
    change P (L 0) = e
    rw [show L 0 = τ from lambdaMap_isCoveringMap.liftPath_zero p τ _, start]
  have equal : P.comp L = cov.liftPath p e (p.source.trans he.symm) :=
    (cov.eq_liftPath_iff' _).mpr ⟨projects, begins⟩
  exact DFunLike.congr_fun equal 1

/-- One lifted lobe with known endpoint forces deck invariance everywhere.
No transitivity of the intermediate covering is assumed. -/
theorem invariant_of_marked_lobe (K : C(E, PuncturedPlane)) (cov : IsCoveringMap K)
    (P : C(ℍ, E)) (proj : K ∘ P = lambdaMap)
    {e : E} (τ : Fibre (K e)) (start : P τ = e)
    (p : Path e e) (w : Word)
    (reaches : (endpoint (p.map K.continuous) τ : ℍ) = wordSL w • (τ : ℍ)) :
    ∀ z : ℍ, P (wordSL w • z) = P z := by
  have ends : P (wordSL w • (τ : ℍ)) = P τ := by
    rw [← reaches, project_endpoint cov P proj _ τ e rfl start, start]
    have lift : p.toContinuousMap = cov.liftPath (p.map K.continuous) e
        ((p.map K.continuous).source.trans rfl) :=
      (cov.eq_liftPath_iff' _).mpr ⟨rfl, p.source⟩
    rw [← lift]
    exact p.target
  have projects : K ∘ (P ∘ (fun z : ℍ => wordSL w • z)) = K ∘ P := by
    rw [← Function.comp_assoc, proj]
    exact funext (lambda_wordSL w)
  exact congrFun (cov.eq_of_comp_eq (P.continuous.comp (wordSL_smul_continuous w))
    P.continuous projects τ ends)

private theorem closes (cov : IsCoveringMap k)
    (P : C(ℍ, E)) (proj : k ∘ P = lambdaMap)
    {x : PuncturedPlane} (τ : Fibre x) (p : Path x x)
    (w : Word) (inv : ∀ z : ℍ, P (wordSL w • z) = P z)
    (reaches : (endpoint p τ : ℍ) = wordSL w • (τ : ℍ)) (he : k (P τ) = x) :
    cov.liftPath p (P τ) (p.source.trans he.symm) 1 = P τ := by
  rw [← project_endpoint cov P proj _ τ (P τ) he rfl, reaches, inv]

end

/-- Both normalized pairs are measured against the same universal cover.
Neither a connector between their basepoints, a lift through K, nor
endpoint closure through K is needed as a hypothesis. -/
theorem lift_of_common_sheets {a μ : ℝ} {ha : 0 < a} {fit : 2*a < 1}
    {hm : 0 < μ} {fits : 2*μ < 1}
    {F : C(Source a, PuncturedPlane)} {K : C(Source μ, PuncturedPlane)}
    {u v : Word} (candidate : HasSheet ha fit F u v)
    (comparison : HasSheet hm fits K u v) (cov : IsCoveringMap K) :
    ∃ G : C(Source a, Source μ), K ∘ G = F := by
  obtain ⟨τ, hL, hR⟩ := candidate
  obtain ⟨sheet, kL, kR⟩ := comparison
  let proj : C(ℍ, PuncturedPlane) := ⟨lambdaMap, lambdaMap_isCoveringMap.continuous⟩
  obtain ⟨P, ⟨start, lifts⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts proj (sheet : ℍ) (origin hm) sheet.2.symm
  have first := invariant_of_marked_lobe K cov P lifts sheet start (leftLobe hm fits) u kL
  have second := invariant_of_marked_lobe K cov P lifts sheet start (rightLobe hm fits) v kR
  have he : K (P τ) = F (origin ha) := (congrFun lifts (τ : ℍ)).trans τ.2
  obtain ⟨G, ⟨_, fact⟩, _⟩ := lift_of_closed_lobes ha fit cov F (P τ) he
    (closes cov P lifts τ _ u first hL he) (closes cov P lifts τ _ v second hR he)
  exact ⟨G, fact⟩

end
end KiwiLean.R400.TraceSixCoverLift
