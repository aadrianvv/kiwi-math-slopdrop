import KiwiLean.R404.Dec23FrameRimCertification
import KiwiLean.R404.Dec23ActualPieceRepresentatives
/-! Exact counting of sites, not an ordinary ensemble law as a hypothesis.
Each true large sealed component weighs the number of roots it owns in the
test cell. A component hitting the outside rim receives zero weight, so a
supercritical infinite cluster is never mistaken for a finite one. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Finset MeasureTheory Real
open scoped ENNReal Classical BigOperators

theorem vertex_sum_from_components (I A:Finset Site)(U:Set Site)(f:Set Site→ℝ)
    (sep:∀a∈A,∀b∈A,a≠b→¬Walk U a b)
    (cover:∀z∈I,z∈U→∃a∈A,z∈sitePiece U a):
    (∑a∈A,((I.filter (fun z=>z∈sitePiece U a)).card:ℝ)*f (sitePiece U a))=
    ∑z∈I,if z∈U then f (sitePiece U z) else 0:=by
  have one a:((I.filter (fun z=>z∈sitePiece U a)).card:ℝ)*f (sitePiece U a)=
      ∑z∈I,if z∈sitePiece U a then f (sitePiece U a) else 0:=by rw [←Finset.sum_filter];simp
  simp_rw [one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z zi
  by_cases zu:z∈U
  · rw [if_pos zu]
    obtain ⟨a,aa,own⟩:=cover z zi zu
    have same:sitePiece U a=sitePiece U z:=by
      ext w;exact ⟨fun h=>own.symm.trans h,fun h=>own.trans h⟩
    rw [Finset.sum_eq_single_of_mem a aa (fun b bb ne=>by
      have empty:z∉sitePiece U b:=fun h=>sep b bb a aa ne (h.trans own.symm)
      rw [if_neg empty]),if_pos own,same]
  · rw [if_neg zu]
    apply Finset.sum_eq_zero
    intro a _
    exact if_neg (fun (h:z∈sitePiece U a)=>zu h.target_mem)

theorem true_sealed_site_sum (ω:Config)(D I A:Finset Site)(frame:Set Site)(inside:I⊆D)
    (df:(D:Set Site)⊆frame)(visible:Set Site→Prop)(f:ℕ∞→ℝ)
    (sep:∀a∈A,∀b∈A,a≠b→¬Walk (openSites ω∩frame) a b)
    (cover:∀z∈I,z∈openSites ω∩frame→∃a∈A,z∈sitePiece (openSites ω∩frame) a):
    let U:=openSites ω∩frame
    let pass:=fun C:Set Site=>Disjoint C (occupiedRim D) ∧ visible C
    (∑a∈A,((I.filter (fun z=>z∈sitePiece U a)).card:ℝ)*
        (if pass (sitePiece U a) then f ((D.filter (fun z=>z∈sitePiece U a)).card:ℕ∞) else 0))=
    ∑z∈I,if z∈U ∧ pass (sitePiece U z) then f (clusterVolume (shiftConfig z ω)) else 0:=by
  intro U pass
  rw [vertex_sum_from_components I A U _ sep cover]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases own:z∈U
  · rw [if_pos own]
    by_cases ok:pass (sitePiece U z)
    · rw [if_pos ok,if_pos ⟨own,ok⟩,sealed_true_cluster_size ω D (inside hz) df ok.1]
    · rw [if_neg ok,if_neg (fun h=>ok h.2)]
  · rw [if_neg own,if_neg (fun h=>own h.1)]

#print axioms vertex_sum_from_components
#print axioms true_sealed_site_sum
end KiwiLean.R404.Triangular.RecordCross
end
