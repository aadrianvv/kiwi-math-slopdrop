import KiwiLean.R405.DiskDeckAbelian
import KiwiLean.R405.GenuineNonidentityLifts
import KiwiLean.R405.PrescribedCoverBiholomorph
/-! # The matrix centralizer is the actual deck group of the recurrent component
Every projective representative below comes from a genuine biholomorphic
lift on the uniformizing disk. In particular neither an unrelated lift
displacement nor convergence/commutativity of a freely prescribed sequence
of matrices can substitute for compact-open recurrence downstairs.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Matrix
open scoped MatrixGroups UpperHalfPlane Manifold ContDiff
noncomputable section

theorem recurrent_analytic_deck_abelian {E X:Type*}
    [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [ChartedSpace ℂ E]
    [TopologicalSpace X] [LocallyCompactSpace X] [ChartedSpace ℂ X]
    (p:E→X) (hp:IsCoveringMap p) (onto:Surjective p) (hr:ProjectionChartReads p)
    (Q:E≃ₜUpperHalfPlane)
    (SLread:∀D:E ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ E,∃A:SL(2,ℝ),∀z:E,(A • Q z)=Q (D z))
    (b:ℕ→X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (rec:Tendsto (fun n=>⟨b n,(b n).continuous⟩:ℕ→C(X,X))
      atTop (𝓝 (ContinuousMap.id X))) (non:∀ᶠ n in atTop,∃x,b n x≠x) :
    let pi:=p ∘ Q.symm
    ∀d e:deck pi,∀z:UpperHalfPlane,(d:UpperHalfPlane ≃ₜ UpperHalfPlane) ((e:UpperHalfPlane ≃ₜ UpperHalfPlane) z)=
      (e:UpperHalfPlane ≃ₜ UpperHalfPlane) ((d:UpperHalfPlane ≃ₜ UpperHalfPlane) z) := by
  classical
  let pi:=p ∘ Q.symm
  let o:=Q.symm UpperHalfPlane.I
  let F (n:ℕ):C(X,X):=⟨b n,(b n).continuous⟩
  obtain ⟨J,ej,lim⟩:=actual_normalized_covering_lifts p hp onto F rec o
  choose L same using fun n=>prescribed_cover_lift_biholomorphic p hp hr (b n) (J n) (ej n) o
  choose A raw using fun n=>SLread (L n)
  have read (n:ℕ) (z:UpperHalfPlane): A n • z=Q (J n (Q.symm z)) := by
    simpa only [Q.apply_symm_apply,same] using raw n (Q.symm z)
  have proj (n:ℕ) (z:UpperHalfPlane):pi (A n • z)=b n (pi z):=by
    simp only [pi,Function.comp_apply,read,Q.symm_apply_apply,ej,F,ContinuousMap.coe_mk]
  have tend (z:UpperHalfPlane):Tendsto (fun n=>A n • z) atTop (𝓝 z):=by
    simpa only [Function.comp_def,read,Q.apply_symm_apply] using (Q.continuous.tendsto (Q.symm z)).comp (lim (Q.symm z))
  have move:∀ᶠ n in atTop,∃z:UpperHalfPlane,A n • z≠z := by
    filter_upwards [non] with n hn
    obtain ⟨y,hy⟩:=hn
    obtain ⟨x,hx⟩:=onto y
    refine ⟨Q x,fun fixed=>hy ?_⟩
    have H:=proj n (Q x)
    simpa only [fixed,pi,Function.comp_apply,Q.symm_apply_apply,hx] using H.symm
  have inherited (d:deck pi):∃M:GL (Fin 2) ℝ,0<M.val.det ∧ ∀z:UpperHalfPlane,M • z=(d:UpperHalfPlane≃ₜUpperHalfPlane) z:=by
    let d':=Q.trans ((d:UpperHalfPlane ≃ₜ UpperHalfPlane).trans Q.symm)
    let T:C(E,E):=⟨d',d'.continuous⟩
    have dp(x:E):p (T x)=p x:=by
      have hh:=congrFun d.2 (Q x)
      change p (Q.symm ((d:UpperHalfPlane≃ₜUpperHalfPlane) (Q x)))=p (Q.symm (Q x)) at hh
      change p (Q.symm ((d:UpperHalfPlane≃ₜUpperHalfPlane) (Q x)))=p x
      simpa only [Q.symm_apply_apply] using hh
    obtain ⟨B,hB⟩:=prescribed_cover_lift_biholomorphic p hp hr (Diffeomorph.refl 𝓘(ℂ) X ω) T dp o
    obtain ⟨M,eq⟩:=SLread B
    refine ⟨SpecialLinearGroup.mapGL ℝ M,?_,?_⟩
    · change 0<((SpecialLinearGroup.mapGL ℝ M).det:ℝˣ).val;rw [SpecialLinearGroup.det_mapGL];norm_num
    · intro z
      have hh:=eq (Q.symm z)
      rw [Q.apply_symm_apply,hB] at hh
      change M • z=Q (Q.symm ((d:UpperHalfPlane≃ₜUpperHalfPlane) (Q (Q.symm z)))) at hh
      simpa only [Q.apply_symm_apply,MulAction.compHom_smul_def] using hh
  exact near_identity_mobius_deck_abelian pi (hp.comp_homeomorph Q.symm)
    (fun n=>SpecialLinearGroup.mapGL ℝ (A n)) (fun n=>b n) (fun n=>continuous_const_smul (SpecialLinearGroup.mapGL ℝ (A n)))
    proj tend move inherited

#print axioms recurrent_analytic_deck_abelian
end
end KiwiLean.R405
