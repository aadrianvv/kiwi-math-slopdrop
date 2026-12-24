module

public import KiwiLean.SpeyerP2bcSupport.P2bFreeMarkedClean
public import KiwiLean.SpeyerP2bcSupport.P2bReserveFacetCount

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical

variable {E : Type}

def finiteMarkMap {n : ℕ} (f : Fin n→E) (i : Fin (n+1)) : Option E :=
  Fin.lastCases none (fun j=>some (f j)) i

theorem finiteMarkMap_injective {n : ℕ} {f : Fin n→E} (hf : Function.Injective f) :
    Function.Injective (finiteMarkMap f) := by
  intro i j h
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp_all [finiteMarkMap,hf.eq_iff]

theorem finiteMarkMap_range {n : ℕ} {f : Fin n→E} (hf : Function.Surjective f) :
    range (finiteMarkMap f)=univ := by
  apply Function.Surjective.range_eq
  rintro (_|i)
  · exact ⟨Fin.last n, by simp [finiteMarkMap]⟩
  · obtain ⟨j,rfl⟩ := hf i
    exact ⟨j.castSucc,by simp [finiteMarkMap]⟩

theorem preimage_old_markImage {n : ℕ} (f : Fin n→E) (W : Set (Fin (n+1))) :
    Option.some ⁻¹' (finiteMarkMap f '' W)=f '' (Fin.castSucc ⁻¹' W) := by
  ext i
  constructor
  · rintro ⟨j,hj,h⟩
    induction j using Fin.lastCases
    · simp [finiteMarkMap] at h
    · exact ⟨_,hj,by simpa [finiteMarkMap] using h⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.castSucc,hj,by simp [finiteMarkMap]⟩

theorem mem_none_markImage {n : ℕ} (f : Fin n→E) (W : Set (Fin (n+1))) :
    none∈finiteMarkMap f '' W ↔ Fin.last n∈W := by
  constructor
  · rintro ⟨j,hj,h⟩
    induction j using Fin.lastCases
    · exact hj
    · simp [finiteMarkMap] at h
  · intro h
    exact ⟨Fin.last n,h,by simp [finiteMarkMap]⟩

variable [Fintype E]

theorem freeMarked_chart_eq {n : ℕ} (N : Matroid E) (hg : N.E=univ) (f : Fin n→E)
    (hf : Function.Surjective f) :
    (freeMarked N).comap (finiteMarkMap f) = addFreePoint (N.comap f) := by
  have rg : range f=N.E := hf.range_eq.trans hg.symm
  have gr : (N.comap f).E=univ := chart_ground N f rg
  apply Matroid.ext_indep
  · rw [addFreePoint_ground _ gr,comap_ground_eq,freeMarked,capMarkMatroid_ground,preimage_univ]
  · intro X _
    have H : zRank ((freeMarked N).comap (finiteMarkMap f)) X =
        zRank (addFreePoint (N.comap f)) X := by
      have L : zRank ((freeMarked N).comap (finiteMarkMap f)) X =
          zRank (freeMarked N) (finiteMarkMap f '' X) := by simp [zRank]
      rw [L,freeMarked,capMarkMatroid_rank,markedRank,preimage_old_markImage,mem_none_markImage,spansRankCut]
      have r : zRank N univ = ((N.comap f).eRank.toNat : ℤ) := by
        rw [←hg,zRank,eRk_ground,chart_rank N f rg]
      have e : zRank N (f '' (Fin.castSucc ⁻¹' X)) = zRank (N.comap f) (Fin.castSucc ⁻¹' X) := by simp [zRank]
      rw [e,r]
      let a := ((N.comap f).eRk (Fin.castSucc ⁻¹' X)).toNat
      let c := (N.comap f).eRank.toNat
      let d : ℕ := if Fin.last n∈X then 1 else 0
      have ha : (↑a : ℕ∞)=(N.comap f).eRk (Fin.castSucc ⁻¹' X) :=
        ENat.natCast_toNat (finite_eRk _ _)
      have hd : (↑d : ℕ∞)=(if Fin.last n∈X then 1 else 0) := by
        dsimp [d]; split <;> simp
      have hr : a≤c := ENat.toNat_le_toNat (eRk_le_eRank _ _) (by rw [←eRk_ground]; exact finite_eRk _ _)
      have rk := addFreePoint_eRk _ gr X
      have orm : (↑(min c (a+d)) : ℕ∞) = min (↑c : ℕ∞) (↑(a+d) : ℕ∞) := by
        rcases le_total c (a+d) with h|h
        · rw [min_eq_left h,min_eq_left (by exact_mod_cast h)]
        · rw [min_eq_right h,min_eq_right (by exact_mod_cast h)]
      rw [←ha,←hd,←Nat.cast_add,←orm] at rk
      simp only [zRank,rk,ENat.toNat_natCast]
      dsimp [a,c] at hr ⊢
      by_cases m : Fin.last n∈X
      · simp only [m,true_and,d,ite_true]
        split_ifs with h <;> omega
      · simpa [m,d,min_eq_right hr] using hr
    rw [indep_iff_eRk_eq_encard_of_finite (Set.toFinite X),indep_iff_eRk_eq_encard_of_finite (Set.toFinite X)]
    have G (M : Matroid (Fin (n+1))) : M.eRk X = (X.encard : ℕ∞) ↔ zRank M X=zCard X := by
      unfold zRank zCard
      rw [Int.ofNat_inj]
      constructor
      · exact congrArg ENat.toNat
      · intro h
        rw [←ENat.natCast_toNat (finite_eRk M X),←ENat.natCast_toNat (finite_encard X),h]
    rw [G,G,H]

theorem reserve_freeMarked_chart {n : ℕ} (N : Matroid E) (hg : N.E=univ)
    (hN : ∀ i,N.IsNonloop i) (hp : 0<zRank N univ)
    (f : Fin (n+1)→E) (hf : Function.Bijective f) :
    rankTop (freeMarked N) = rankTop (addFreePoint (N.comap f)) := by
  have H := rankTop_chart_connected (freeMarked N) (finiteMarkMap f)
    (finiteMarkMap_injective hf.1)
    ((finiteMarkMap_range hf.2).trans (capMarkMatroid_ground _ _ _).symm)
    (freeMarked_clean_of_loopless N hg hN hp)
    (freeMarked_connected_of_loopless N hg hN)
  rwa [freeMarked_chart_eq N hg f hf.2,eq_comm] at H

#print axioms reserve_freeMarked_chart
end KiwiLean.Speyer.Structure.Cells
