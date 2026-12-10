import KiwiLean.Nill.Wave1_1SectionSignatures

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]

omit [Fintype I] [FiniteDimensional ℝ E] in
theorem activeFace_eq_iff_same_signature (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (D : Set E)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    activeFace l b D x = activeFace l b D y ↔ ∀ i, l i x = b i ↔ l i y = b i := by
  constructor
  · intro he
    have hxx : x ∈ activeFace l b D x := ⟨hx,fun _ h => h⟩
    have hyy : y ∈ activeFace l b D y := ⟨hy,fun _ h => h⟩
    exact fun i => ⟨(he ▸ hyy : y ∈ activeFace l b D x).2 i,
      (he ▸ hxx : x ∈ activeFace l b D y).2 i⟩
  · intro H
    ext z
    exact ⟨fun ⟨hz,h⟩ => ⟨hz,fun i hi => h i ((H i).mpr hi)⟩,
      fun ⟨hz,h⟩ => ⟨hz,fun i hi => h i ((H i).mp hi)⟩⟩

def upperExposedFaces (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) : Set (Set E) :=
  {G | IsExposed ℝ (halfspacePolytope l b) G ∧ activeFace l b (halfspacePolytope l b) x ⊂ G}

local notation "P₀" => halfspacePolytope
local notation "A₀" => activeFace

/-- Faces strictly above the active face at x correspond bijectively to
nonempty exposed faces of its transverse tangent figure. The witness
pair has exactly the same inherited tight equations. -/
theorem figure_upper_face_bijection (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : E} (hx : x ∈ P₀ l b) (W : Submodule ℝ E)
    (hW : IsCompl (tangentLineality l b x) W) :
    ∃ e : upperExposedFaces l b x ≃ nonemptyExposedFaces (faceFigure l b x W),
      ∀ G : upperExposedFaces l b x, ∃ y ∈ P₀ l b, ∃ z ∈ faceFigure l b x W,
        (G : Set E) = A₀ l b (P₀ l b) y ∧
        (e G : Set W) = A₀ (fun i : ActiveIndex l b x => (l i).comp W.subtype) 0
          (faceFigure l b x W) z ∧
        ∀ i, l i y = b i ↔ l i x = b i ∧ l i (z:E) = 0 := by
  classical
  let P := P₀ l b
  let Q := faceFigure l b x W
  let F := A₀ l b P x
  let L (i : ActiveIndex l b x) := (l i).comp W.subtype
  have hxF : x ∈ F := ⟨hx,fun _ h => h⟩
  have H (G : upperExposedFaces l b x) : ∃ y ∈ P, ∃ z ∈ Q,
      (G:Set E) = A₀ l b P y ∧ ∀ i, l i y = b i ↔ l i x = b i ∧ l i (z:E) = 0 := by
    have hFG := (Set.ssubset_iff_subset_ne.mp G.property.2).1
    have hGx : x ∈ (G : Set E) := hFG hxF
    have hP : P = P ∩ {x | (0:E →ₗ[ℝ] ℝ) x = 0} := by simp
    obtain ⟨y,hy,he⟩ := exposed_section_has_exact_active_point l b 0 0
      (hP ▸ G.property.1) (⟨x,hGx⟩ : (G:Set E).Nonempty)
    rw [← hP] at he
    have hyG : y ∈ P := G.property.1.subset hy
    have hX : x ∈ A₀ l b P y := he ▸ hGx
    have hyF : y ∉ F := by
      intro hy'
      have he' : F = A₀ l b P y := (activeFace_eq_iff_same_signature l b P hx hyG).mpr
        (fun i => ⟨hy'.2 i,hX.2 i⟩)
      exact (Set.ssubset_iff_subset_ne.mp G.property.2).2 (he'.trans he.symm)
    obtain ⟨z,hz,hzE⟩ := outside_face_projected_to_figure l b hx W hW hyG hyF
    exact ⟨y,hyG,z,hz,he,fun i => ⟨fun eq => ⟨hX.2 i eq,(hzE ⟨i,hX.2 i eq⟩).mp eq⟩,
      fun ⟨hi,hz'⟩ => (hzE ⟨i,hi⟩).mpr hz'⟩⟩
  choose y hy z hz hG hlink using H
  let φ (G : upperExposedFaces l b x) : nonemptyExposedFaces Q :=
    ⟨A₀ L 0 Q (z G),activeFace_isExposed L 0 inter_subset_left (z G),
      ⟨z G,hz G,fun _ h => h⟩⟩
  have hφin : Function.Injective φ := by
    intro S T he
    have HE := congrArg (fun G : nonemptyExposedFaces Q => G.val) he
    change A₀ L 0 Q (z S) = A₀ L 0 Q (z T) at HE
    have H' := (activeFace_eq_iff_same_signature L 0 Q (hz S) (hz T)).mp HE
    apply Subtype.ext
    rw [hG S,hG T]
    apply (activeFace_eq_iff_same_signature l b P (hy S) (hy T)).mpr
    intro i
    rw [hlink S i,hlink T i]
    exact ⟨fun ⟨hi,h⟩ => ⟨hi,(H' ⟨i,hi⟩).mp h⟩,fun ⟨hi,h⟩ => ⟨hi,(H' ⟨i,hi⟩).mpr h⟩⟩
  have hφsur : Function.Surjective φ := by
    intro G
    obtain ⟨q,hq,hqG⟩ := faceFigure_exposed_active l b x W G.property.1 G.property.2
    obtain ⟨p,hp,hpF,hpeq⟩ := figure_point_lifts_to_tight_signature l b hx W (G.property.1.subset hq)
    let U := A₀ l b P p
    have hFU : F ⊆ U := fun w h =>
      ⟨h.1,fun i hi => h.2 i ((hpeq i).mp hi).1⟩
    let S : upperExposedFaces l b x := ⟨U,activeFace_isExposed l b (fun _ h => h) p,
      Set.ssubset_iff_subset_ne.mpr ⟨hFU,fun he => hpF (he ▸ (show p ∈ U from ⟨hp,fun _ h => h⟩))⟩⟩
    have hS : A₀ l b P p = A₀ l b P (y S) := hG S
    have hY := (activeFace_eq_iff_same_signature l b P hp (hy S)).mp hS
    have H (i : ActiveIndex l b x) : L i (z S) = 0 ↔ L i q = 0 := by
      change l i (z S:E) = 0 ↔ l i (q:E) = 0
      exact ⟨fun hh => ((hpeq i).mp ((hY i).mpr ((hlink S i).mpr ⟨i.property,hh⟩))).2,
        fun hh => ((hlink S i).mp ((hY i).mp ((hpeq i).mpr ⟨i.property,hh⟩))).2⟩
    refine ⟨S,Subtype.ext ?_⟩
    change A₀ L 0 Q (z S) = (G : Set W)
    rw [hqG]
    exact (activeFace_eq_iff_same_signature L 0 Q (hz S) (G.property.1.subset hq)).mpr H
  let e := Equiv.ofBijective φ ⟨hφin,hφsur⟩
  exact ⟨e,fun G => ⟨y G,hy G,z G,hz G,hG G,rfl,hlink G⟩⟩

#print axioms figure_upper_face_bijection
end KiwiLean.Wave1_1
