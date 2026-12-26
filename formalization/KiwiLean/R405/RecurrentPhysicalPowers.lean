import KiwiLean.R405.ActualComponentBiholomorphism
import KiwiLean.R405.GenuineNonidentityLifts

/-! # The recurrent biholomorphisms are actual positive powers of the original map
Neither the downstairs sequence nor its eventual displacement is postulated.
They are obtained from compactness and the surviving oval in the maximal
component selected by its original marked point. Global noninjectivity rules
out the identity on every genuine open set by analytic continuation.
-/
namespace KiwiLean.R405.DynamicsCertificate
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
noncomputable section

private def recurrentPower {V:Type*} [TopologicalSpace V] [ChartedSpace ℂ V]
    (B : V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) : ℕ → V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V
  | 0 => Diffeomorph.refl 𝓘(ℂ) V ω
  | n+1 => B.trans (recurrentPower B n)

private theorem recurrentPower_eval {V:Type*} [TopologicalSpace V] [ChartedSpace ℂ V]
    (B : V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) (n:ℕ) (x:V) : recurrentPower B n x=B^[n] x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (B x)

theorem recurrent_original_component_powers {Z:Type*}
    [MetricSpace Z] [CompactSpace Z] [SecondCountableTopology Z] [LocallyConnectedSpace Z]
    [PreconnectedSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
    (f:C(Z,Z)) (fo:IsOpenMap f) (hf:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (non:¬Injective f)
    {K:Set Z} (kc:IsPreconnected K) (kk:IsCompact K) (ki:K.Infinite) {x:Z} (hx:x∈K)
    (onto:f '' K=K) (localNormal:∀ a∈K,∃ U∈𝓝 a,∀ seq:ℕ→ℕ, ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∃ g:Z→Z,
      TendstoLocallyUniformlyOn (fun n => (iterMap f (seq (φ n)):Z→Z)) g atTop U) :
    let V := trueFatouOpen f x
    ∃ (m:ℕ→ℕ) (b:ℕ→V ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V), Tendsto m atTop atTop ∧
      (∀n (v:V),(b n v:Z)=f^[m n] (v:Z)) ∧
      Tendsto (fun n=>⟨b n,(b n).continuous⟩:ℕ→C(V,V)) atTop (𝓝 (ContinuousMap.id V)) ∧
      ∀ᶠ n in atTop,∃v:V,b n v≠v := by
  let V:=trueFatouOpen f x
  obtain ⟨B,F,_,phys,eqF,_,⟨m,cof,lim⟩,_⟩:=actual_component_biholomorphism f fo hf kc kk ki hx onto localNormal
  have asF:(F:V→V)=B:=funext eqF
  let b:=fun n=>recurrentPower B (m n)
  have read (n:ℕ) (v:V) : (b n v:Z)=f^[m n] (v:Z):=by
    change ((recurrentPower B (m n) v:V):Z)=_
    rw [recurrentPower_eval]
    exact (show Semiconj (Subtype.val:V→Z) B f from phys).iterate_right (m n) v
  have eq (n:ℕ) : (⟨b n,(b n).continuous⟩:C(V,V)) = iterMap F (m n) := by
    apply ContinuousMap.ext
    intro v
    change recurrentPower B (m n) v=F^[m n] v
    rw [recurrentPower_eval,asF]
  refine ⟨m,b,cof,read,lim.congr' (Eventually.of_forall (fun n=>(eq n).symm)),?_⟩
  have xV:x∈V := mem_connectedComponentIn (normal_curve_in_fatou_interior f localNormal hx)
  filter_upwards [cof.eventually_ge_atTop 1] with n hn
  obtain ⟨y,hy,move⟩:=every_positive_iterate_moves_open_point f (m n) hn non
    (manifoldSources Z) (manifoldTargets Z) (manifold_holomorphic_reads (hf.iterate _))
    (manifold_holomorphic_reads contMDiff_id) V.isOpen ⟨x,xV⟩
  exact ⟨⟨y,hy⟩,fun e=>move ((read n ⟨y,hy⟩).symm.trans (congrArg Subtype.val e))⟩

#print axioms recurrent_original_component_powers
end
end KiwiLean.R405.DynamicsCertificate
