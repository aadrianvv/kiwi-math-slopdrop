module

public import KiwiLean.SpeyerP2bcSupport.SignedRay
public import KiwiLean.SpeyerP2bcSupport.P2bTightGroupWeight

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Polynomial
open scoped Classical BigOperators

variable {E : Type} [Fintype E]

theorem signedRankTop_ground_chart {n : ℕ} (M : Matroid E) (f : Fin (n+1) ↪ E)
    (hf : range f=M.E) :
    signedRankTop (M.comap f)=signedRankTop M := by
  let L := M.comap f
  have lg : L.E=univ := chart_ground M f hf
  have mp : L.mapEmbedding f=M := map_comap hf.ge f.injective.injOn
  have eqC := circuitComponentCount_mapEmbedding_exact L f
  rw [mp] at eqC
  unfold signedRankTop
  rw [eqC]
  by_cases hc : cleanGround L
  · have K := rankTop_mapEmbedding_all_clean L f hc
    rw [mp] at K
    change (-1:ℝ)^(circuitComponentCount L)*rankTop L= _
    rw [←K]
  · have hl : L.E≠∅ := lg ▸ univ_nonempty.ne_empty
    have hm : M.E≠∅ := (hf ▸ Set.range_nonempty f).ne_empty
    have hM : ¬ cleanGround M := fun H=>hc (chart_clean M f f.injective hf H)
    have H₀ : rankTop L=0 := by simp [rankTop,actualG,hl,hc]
    have H₁ : rankTop M=0 := by simp [rankTop,actualG,hm,hM]
    rw [H₀,H₁]

theorem flatWeightViaMinors_intrinsic {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hN : ∀ i,M.IsNonloop i) {F : Set (Fin (n+2))}
    (hFn : F.Nonempty) (hFp : F≠univ) :
    flatWeightViaMinors M F = intrinsicReserve (M ↾ F) * (-signedRankTop (M ／ F)) := by
  let x := centeredCutPoint F
  let s := cutOrderChoice F
  let hs := cutOrderChoice_refines F
  let a := levelAt s x 0
  let b := levelAt s x (Fin.last (n+1))
  let L := canonicalBlock M s x hs a
  let T := canonicalBlock M s x hs b
  let f : Fin (fiberSpan s x a+1) ↪ Fin (n+2) :=
    ⟨blockEnumeration s s x hs a,blockEnumeration_injective s s x hs a⟩
  let g : Fin (fiberSpan s x b+1) ↪ Fin (n+2) :=
    ⟨blockEnumeration s s x hs b,blockEnumeration_injective s s x hs b⟩
  have el : blockMatroid M x (x.val (s 0))=M ↾ F := blockMatroid_first_cut M F hFn s hs
  have er : blockMatroid M x (x.val (s (Fin.last (n+1))))=M ／ F :=
    blockMatroid_last_cut M hg F hFp s hs
  have lf : range f=(M ↾ F).E := by
    have K := blockEnumeration_range M s s x hs hs a
    change range f=(blockMatroid M x (x.val (s 0))).E at K
    rwa [el] at K
  have rg : range g=(M ／ F).E := by
    have K := blockEnumeration_range M s s x hs hs b
    change range g=(blockMatroid M x (x.val (s (Fin.last (n+1))))).E at K
    rwa [er] at K
  have Ll : L=(M ↾ F).comap f := by
    change (blockMatroid M x (x.val (s 0))).comap f=_
    rw [el]
  have Tr : T=(M ／ F).comap g := by
    change (blockMatroid M x (x.val (s (Fin.last (n+1))))).comap g=_
    rw [er]
  have hnF (i : Fin (n+2)) (hi : i∈(M ↾ F).E) : (M ↾ F).IsNonloop i :=
    restrict_isNonloop_iff.mpr ⟨hN i,hi⟩
  have K := intrinsicReserve_eq_chart (M ↾ F) f lf hnF
  have J := signedRankTop_ground_chart (M ／ F) g rg
  rw [←Ll] at K
  rw [←Tr] at J
  have hr : (addFreePoint L).eRank=L.eRank := addFreePoint_rank_eq L (canonicalBlock_ground M s x hs a)
  change (-1:ℝ)^(1+circuitComponentCount T)*(actualG (addFreePoint L)).coeff L.eRank.toNat *
      (actualG T).coeff T.eRank.toNat = _
  rw [K,←J,signedRankTop,rankTop,rankTop,hr,pow_add,pow_one]
  ring

#print axioms flatWeightViaMinors_intrinsic
end KiwiLean.Speyer.Structure.Cells
