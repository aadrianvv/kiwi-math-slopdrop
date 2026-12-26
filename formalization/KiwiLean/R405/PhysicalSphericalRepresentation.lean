import KiwiLean.R405.CompactSphereRationalPair
import KiwiLean.R405.CompactSchwarzAlgebraic
import KiwiLean.R405.ActualSphereAnalyticity
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.DenseEmbedding

/-! # The actual holomorphic spherical normalization maps have homogeneous pairs
An intrinsic sphere endomorphism, not an already chosen fraction, yields the
original pointwise map on *both* projective charts in a normalized presentation.
Thus ordinary rational branch data can be used after genuine uniformization. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial CompactCertificate
open scoped OnePoint Polynomial Manifold ContDiff
noncomputable section

theorem spherical_lift_physical_read {D:ℂ→OnePoint ℂ} (h:SphericalAnalyticLift D) :
    SphereHolRead D := by
  obtain ⟨u,hu,eq|eq⟩:=h
  · refine ⟨fun _=>hu.congr ?_,fun hz=>False.elim ?_⟩
    · exact eq.mono fun t ht=>by simp [ht]
    · exact OnePoint.coe_ne_infty (u 0) (eq.self_of_nhds.symm.trans hz)
  · have eq':D=ᶠ[𝓝 0] reciprocalRead ∘ u:=eq
    refine ⟨?_,fun _=>⟨u,hu,eq'⟩⟩
    intro hn
    have nz:u 0≠0:=by
      intro ez
      exact hn (eq'.self_of_nhds.trans (by simp [ez,reciprocalRead]))
    refine (hu.inv nz).congr ?_
    exact eq'.mono fun t ht=>by simp [ht]

theorem genuine_sphere_coordinate_reads (F:OnePoint ℂ→OnePoint ℂ)
    (hol:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (z:OnePoint ℂ) : SphereHolRead (F ∘ sphereSource z) :=
  spherical_lift_physical_read ((intrinsic_iff_spherical_lift _).mp
    ((hol (sphereSource z 0)).comp 0 ((intrinsic_iff_spherical_lift _).mpr (sphereSource_hol z))))

theorem physical_reduced_polynomials (F:OnePoint ℂ→OnePoint ℂ)
    (hol:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hfinite:∃z,F z≠(OnePoint.infty : OnePoint ℂ)) :
    ∃ (E:Finset ℂ) (A B:ℂ[X]),B≠0 ∧ IsCoprime A B ∧
      ∀z:ℂ,z∉E → B.eval z≠0 ∧ F (z:OnePoint ℂ)=((A.eval z/B.eval z:ℂ):OnePoint ℂ) := by
  classical
  have H:=genuine_sphere_coordinate_reads F hol
  have no:=no_open_pole_from_finite_value F hol.continuous sphereSource sphereSource_zero sphereSource_map H hfinite
  have fin:=finite_spherical_poles F hol.continuous sphereSource sphereSource_zero sphereSource_map H (fun x _=>no x)
  let S:=((↑):ℂ→OnePoint ℂ) ⁻¹' (F ⁻¹' {(OnePoint.infty : OnePoint ℂ)})
  have sf:S.Finite:=fin.preimage OnePoint.coe_injective.injOn
  let E:=sf.toFinset
  let f:ℂ→ℂ:=fun t=>affineRead (F t)
  have pole_test (t:ℂ):t∈E ↔ F (t:OnePoint ℂ)=(OnePoint.infty : OnePoint ℂ):=by simp [E,S]
  have mr (z:ℂ):MeromorphicAt f z:=by
    have v:(MeromorphicAt (f ∘ (·+z)) (0:ℂ)):=(H (z:OnePoint ℂ)).meromorphic
    simpa only [zero_add] using meromorphicAt_comp_add_const_iff_meromorphicAt.mp v
  have reg (z:ℂ) (hz:z∉E):AnalyticAt ℂ f z:=by
    have nz:F (z:OnePoint ℂ)≠(OnePoint.infty : OnePoint ℂ):=fun e=>hz ((pole_test z).mpr e)
    have h:AnalyticAt ℂ (f ∘ (·+z)) (0:ℂ):=(H (z:OnePoint ℂ)).1 (by simpa [sphereSource_zero] using nz)
    have co:AnalyticAt ℂ (·-z) z:=by fun_prop
    have at0:AnalyticAt ℂ (f ∘ (·+z)) (z-z):=by simpa only [sub_self] using h
    simpa only [Function.comp_def,sub_add_cancel] using AnalyticAt.comp (f:=fun t:ℂ=>t-z) at0 co
  have tail:MeromorphicAt (fun t:ℂ=>f t⁻¹) 0:=by
    refine (H ((OnePoint.infty : OnePoint ℂ):OnePoint ℂ)).meromorphic.congr ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn:t≠0:=ht
    simp [f,sphereSource,inverseParameter,hn]
  obtain ⟨A,B,nz,cp,eq⟩:=sphere_meromorphic_reduced_pair f E mr reg tail
  refine ⟨E,A,B,nz,cp,?_⟩
  intro z hz
  obtain ⟨bn,val⟩:=eq z hz
  refine ⟨bn,?_⟩
  have h:F (z:OnePoint ℂ)≠(OnePoint.infty : OnePoint ℂ):=fun e=>hz ((pole_test z).mpr e)
  cases hv:F (z:OnePoint ℂ) using OnePoint.rec with
  | infty=>exact False.elim (h hv)
  | coe w=>
    have h':w=A.eval z/B.eval z:=by simpa [f,hv] using val
    exact congrArg ((↑):ℂ→OnePoint ℂ) h'

/-- The projective data are normalized in their *actual* common degree. The
identity includes all finite exceptional poles and infinity by continuity;
the same pair is globally nonconstant in the literal polynomial sense. -/
theorem actual_holomorphic_sphere_rational (F:OnePoint ℂ→OnePoint ℂ)
    (hol:ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (nonc:∃x y,F x≠F y) :
    ∃(n:ℕ)(A B:ℂ[X]), n=max A.natDegree B.natDegree ∧ B≠0 ∧ IsCoprime A B ∧
      (∀z:ℂ,A.eval z≠0 ∨ B.eval z≠0) ∧ (A.coeff n≠0 ∨ B.coeff n≠0) ∧
      (∀c:ℂ,A≠C c*B) ∧ F=sphereRational n A B := by
  classical
  obtain ⟨x,y,hxy⟩:=nonc
  have fin:∃z,F z≠(OnePoint.infty : OnePoint ℂ):=by by_contra! h; exact hxy ((h x).trans (h y).symm)
  obtain ⟨E,A,B,nq,copr,he⟩:=physical_reduced_polynomials F hol fin
  let n:=max A.natDegree B.natDegree
  have amax:A.natDegree≤n:=le_max_left _ _
  have bmax:B.natDegree≤n:=le_max_right _ _
  have nc (z:ℂ):A.eval z≠0 ∨ B.eval z≠0:=by
    obtain ⟨u,v,b⟩:=copr
    have e:=congrArg (Polynomial.eval z) b
    by_contra! bad
    simp [bad.1,bad.2] at e
  have top:A.coeff n≠0 ∨ B.coeff n≠0:=by
    by_cases h:B.natDegree=n
    · right;rw [←h,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nq
    · have a:A.natDegree=n:=by unfold n at *;omega
      have nz:A≠0:=by intro ez;subst A;simp [n] at h
      left;rw [←a,coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  let U:=((E:Set ℂ)ᶜ)
  let incl:U→OnePoint ℂ:=fun z=>((z.1:ℂ):OnePoint ℂ)
  have dens:Dense U:=E.finite_toSet.countable.dense_compl ℝ
  have di:DenseRange incl:=OnePoint.denseRange_coe.comp (denseRange_subtype_val.mpr dens) OnePoint.continuous_coe
  have neq(c:ℂ):A≠C c*B:=by
    intro eq
    have idF:F=fun _=>(c:OnePoint ℂ):=by
      apply di.equalizer hol.continuous continuous_const
      funext z
      obtain ⟨nz,v⟩:=he z.1 z.2
      simpa [incl,eq,nz] using v
    exact hxy (by rw [idF])
  have cr:Continuous (sphereRational n A B):=(sphere_rational_intrinsic n A B amax bmax nc top).continuous
  refine ⟨n,A,B,rfl,nq,copr,nc,top,neq,di.equalizer hol.continuous cr ?_⟩
  funext z
  obtain ⟨nz,v⟩:=he z.1 z.2
  simpa [incl,sphereRational,projectiveValue,nz] using v

#print axioms genuine_sphere_coordinate_reads
#print axioms physical_reduced_polynomials
#print axioms actual_holomorphic_sphere_rational
end
end KiwiLean.R405
