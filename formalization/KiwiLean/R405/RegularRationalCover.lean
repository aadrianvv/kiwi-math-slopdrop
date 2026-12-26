import KiwiLean.R405.RationalRegularFibers
import KiwiLean.R405.OriginalRationalNeighborhoods
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
/-! # The connected regular covering in the actual rational source
Remove finitely many *target* values, including all requested additional
values and their conjugates. The restricted source is the complement of an
actual finite set, hence path-connected. A real circle homeomorphism
therefore supplies a genuine regular fibre with exactly one real sheet. -/
namespace KiwiLean.R405
open Set Filter Function Topology Polynomial Complex
open scoped OnePoint ComplexConjugate Polynomial
noncomputable section

theorem cover_of_local_left_inverses {X Y:Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] {f:X→Y} (cf:Continuous f)
    (of':IsOpenMap f) {V:Set Y} (rev:∀x,f x∈V→∃ L:Y→X,∀ᶠw in 𝓝 x,L (f w)=w) :
    IsCoveringMapOn f V := by
  apply IsCoveringMapOn.of_isLocalHomeomorphOn cf
  apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr
  intro x hx
  obtain ⟨L,hL⟩:=rev x hx
  let U:=interior {w:X|L (f w)=w}
  have ux:x∈U:=mem_interior_iff_mem_nhds.mpr hL
  have inv:InjOn f U := by
    intro a ha b hb eq
    have A:L (f a)=a:=(interior_subset (s:={w:X|L (f w)=w}) ha)
    have B:L (f b)=b:=(interior_subset (s:={w:X|L (f w)=w}) hb)
    exact A.symm.trans ((congrArg L eq).trans B)
  exact ⟨U,isOpen_interior.mem_nhds ux,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (cf.comp continuous_subtype_val) (injOn_iff_injective.mp inv) (of'.domRestrict isOpen_interior)⟩

theorem punctured_sphere_path_connected (S:Set (OnePoint ℂ)) (fin:S.Finite) (inf:∞∈S) :
    IsPathConnected Sᶜ := by
  let A:Set ℂ:=((↑):ℂ→OnePoint ℂ) ⁻¹' S
  have fa:A.Finite:=fin.preimage OnePoint.coe_injective.injOn
  have pc:=fa.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have e:((↑):ℂ→OnePoint ℂ) '' Aᶜ=Sᶜ := by
    ext z
    cases z using OnePoint.rec with
    | infty=>simp [inf]
    | coe x=>simp [A]
  rw [←e]
  exact pc.image OnePoint.continuous_coe

theorem actual_regular_real_cover (n:ℕ) (P Q:ℂ[X]) (pn:P.natDegree≤n) (qn:Q.natDegree≤n)
    (nc:∀z:ℂ,P.eval z≠0 ∨ Q.eval z≠0) (top:P.coeff n≠0 ∨ Q.coeff n≠0) (nq:Q≠0)
    (nonc:∀c:ℂ,P≠Polynomial.C c*Q) (E:Set (OnePoint ℂ)) (fin:E.Finite)
    (real:Function.Commute (sphereRational n P Q) (OnePoint.map (conj:ℂ→ℂ)))
    (line:InjOn (sphereRational n P Q) {z|OnePoint.map (conj:ℂ→ℂ) z=z}) :
    let f:=sphereRational n P Q
    let j:=OnePoint.map (conj:ℂ→ℂ)
    ∃ B:Set (OnePoint ℂ),B.Finite ∧ E⊆B ∧ ∞∈B ∧ f ∞∈B ∧ (∀z,j z∈B ↔ z∈B) ∧
      IsCoveringMap (Bᶜ.restrictPreimage f) ∧ IsPathConnected (f ⁻¹' Bᶜ) ∧
      ∃x:OnePoint ℂ,f x∉B ∧ j x=x ∧ j (f x)=f x ∧
        ∀a:OnePoint ℂ,f a=f x → j a=a → a=x := by
  classical
  let f:=sphereRational n P Q
  let j:=OnePoint.map (conj:ℂ→ℂ)
  have jj:Involutive j:=by intro x; cases x using OnePoint.rec <;> simp [j]
  obtain ⟨T,ft,rev⟩:=rational_generic_local_inverse n P Q nq nonc
  let A:=insert ∞ (insert (f ∞) (T∪E))
  let B:=A ∪ j '' A
  have fa:A.Finite:=((ft.union fin).insert _).insert _
  have fb:B.Finite:=fa.union (fa.image j)
  have le:T∪E⊆B:=fun _ h=>Or.inl (mem_insert_of_mem _ (mem_insert_of_mem _ h))
  have in0:f ∞∈B:=Or.inl (mem_insert_of_mem _ (mem_insert _ _))
  have symB (z:OnePoint ℂ) : j z∈B ↔ z∈B := by
    have front (w:OnePoint ℂ) : w∈B→j w∈B := by
      rintro (a|⟨u,hu,rfl⟩)
      · exact Or.inr ⟨w,a,rfl⟩
      · exact Or.inl (by simpa only [jj u] using hu)
    exact ⟨fun h=>by simpa only [jj z] using front _ h,front _⟩
  have fo : Continuous f ∧ IsOpenMap f := by
    simpa only [Function.iterate_one] using original_rational_neighborhoods n P Q pn qn nc top nq nonc 1
  have cv := cover_of_local_left_inverses (V:=Bᶜ) fo.1 fo.2
    (fun z hz=>rev z (fun h=>hz (le (Or.inl h))))
  have fp:(f ⁻¹' B).Finite:=fb.preimage' (fun y _=>by
    simpa only [Function.iterate_one] using sphere_rational_finite_iters n P Q nq nonc 1 y)
  let rr:ℝ→OnePoint ℂ:=fun t=>((t:ℂ):OnePoint ℂ)
  have ir:Injective rr:=OnePoint.coe_injective.comp Complex.ofReal_injective
  obtain ⟨t,nt⟩:=(fp.preimage ir.injOn).exists_notMem
  have fix:j (rr t)=rr t:=by simp [rr,j]
  refine ⟨B,fb,(fun _ hx=>le (Or.inr hx)),Or.inl (mem_insert _ _),in0,symB,
    cv.isCoveringMap_restrictPreimage,punctured_sphere_path_connected _ fp in0,rr t,nt,fix,?_,?_⟩
  · exact (real (rr t)).symm.trans (congrArg f fix)
  · intro a h ha
    exact line ha fix h

#print axioms cover_of_local_left_inverses
#print axioms punctured_sphere_path_connected
#print axioms actual_regular_real_cover
end
end KiwiLean.R405
