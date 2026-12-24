module

public import KiwiLean.SpeyerP2bcSupport.P2bInteriorRankConverse

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

variable {E J : Type} [Fintype E] [Fintype J]

/-- Cutting a series-join base polytope along simultaneous rank
saturations on the unmarked exterior only cuts its right factor. -/
theorem seriesJoin_saturated_face (L R : Matroid E) (p : E) (hi : L.E∩R.E={p})
    (hl : ¬L.IsColoop p) (hr : ¬R.IsColoop p)
    (Q : Matroid E) (hQ : Q.E=L.E∪R.E) (pQ : ¬Q.IsColoop p)
    (cuts : J→Set E) (hc : ∀ i,cuts i⊆R.E\{p})
    (hbase : ∀ B, Q.IsBase B ↔
      (seriesJoin L R p hi hl hr).IsBase B ∧ ∀ i,R.IsBasis (B∩cuts i) (cuts i)) :
    ∃ (R' : Matroid E) (e : L.E∩R'.E={p}) (hn : ¬R'.IsColoop p),
        Q=seriesJoin L R' p e hl hn ∧ R'.E=R.E ∧
        ∀ B, R'.IsBase B ↔ R.IsBase B ∧ ∀ i,R.IsBasis (B∩cuts i) (cuts i) := by
  classical
  have side (U V : Set E) (hU : L.IsBase U) (i : J) : (U∪V)∩cuts i=V∩cuts i := by
    ext x
    have H (h : x∈U) (k : x∈cuts i) : False := by
      have hh := hc i k
      have Hp : x∈L.E∩R.E := ⟨hU.subset_ground h,hh.1⟩
      rw [hi] at Hp
      exact hh.2 Hp
    simp only [mem_inter_iff,mem_union]
    tauto
  obtain ⟨B,hB,hpB⟩ := exists_base_avoiding pQ
  obtain ⟨hb,w⟩ := (hbase B).mp hB
  obtain ⟨U,V,hU,hV,_,rfl⟩ := (seriesJoin_base L R p hi hl hr B).mp hb
  have sat (i : J) : R.IsBasis (V∩cuts i) (cuts i) := by
    have H := w i
    rwa [side U V hU] at H
  obtain ⟨R',hg,hR⟩ := rankSaturated_face_model R cuts (fun i=>(hc i).trans sdiff_subset) V hV sat
  have pe : L.E∩R'.E={p} := by rw [hg,hi]
  have pc : ¬R'.IsColoop p := by
    intro cpf
    exact hpB (mem_union_right _ (cpf.mem_of_isBase ((hR V).mpr ⟨hV,sat⟩)))
  refine ⟨R',pe,pc,?_,hg,hR⟩
  apply Matroid.ext_isBase
  · rw [seriesJoin_ground,hg,hQ]
  · intro B _
    rw [hbase,seriesJoin_base L R' p pe hl pc B]
    constructor
    · rintro ⟨h,w⟩
      obtain ⟨A,D,hA,hD,hn,rfl⟩ := (seriesJoin_base L R p hi hl hr B).mp h
      refine ⟨A,D,hA,(hR D).mpr ⟨hD,?_⟩,hn,rfl⟩
      intro i
      have H := w i
      rwa [side A D hA] at H
    · rintro ⟨A,D,hA,hD,hn,rfl⟩
      have HH := (hR D).mp hD
      refine ⟨(seriesJoin_base L R p hi hl hr _).mpr ⟨A,D,hA,HH.1,hn,rfl⟩,?_⟩
      intro i
      rw [side A D hA]
      exact HH.2 i

#print axioms seriesJoin_saturated_face
end KiwiLean.Speyer.Structure.Penultimate
