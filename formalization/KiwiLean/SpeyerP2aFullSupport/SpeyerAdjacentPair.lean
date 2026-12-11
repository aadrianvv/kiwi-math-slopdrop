module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRankCuts

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
variable {E K : Type*} [Finite E] [CommRing K]

noncomputable def takes (M : Matroid E) (U : Set E) (i : E) : Bool :=
  @decide (zRank M U < zRank M (insert i U)) (Classical.propDecidable _)

theorem takes_rank_increment (M : Matroid E) (U : Set E) (i : E) :
    (takes M U i).toNat = zRank M (insert i U) - zRank M U := by
  have ha := zRank_mono M (subset_insert i U)
  have hb := zRank_insert_le M i U
  unfold takes
  by_cases h : zRank M U < zRank M (insert i U) <;> simp [h] <;> omega

theorem adjacent_takes_sum (M : Matroid E) (U : Set E) (i j : E) :
    (takes M U i).toNat + (takes M (insert i U) j).toNat =
      (takes M U j).toNat + (takes M (insert j U) i).toNat := by
  exact_mod_cast (show
    ((takes M U i).toNat : ℤ) + (takes M (insert i U) j).toNat =
      ((takes M U j).toNat : ℤ) + (takes M (insert j U) i).toNat by
    simp only [takes_rank_increment]
    rw [Set.insert_comm j i U]
    ring)

def reducedFactor (T u v : K) (basis last : Bool) : K :=
  if basis then T+u else (1+v*T)*(if last then 1 else T)

theorem reducedFactor_pair (T u v : K) (a b l m : Bool)
    (ha : l = true → a = false) (hb : m = true → b = false) :
    reducedFactor T u v a l * reducedFactor T u v b m =
      (T+u)^(a.toNat+b.toNat) * (1+v*T)^(2-(a.toNat+b.toNat)) *
        T^(2-(a.toNat+b.toNat)-(l.toNat+m.toNat)) := by
  cases a <;> cases b <;> cases l <;> cases m <;>
    simp_all [reducedFactor] <;> ring

theorem adjacent_reducedFactor_collision
    (M : Matroid E) (U : Set E) (i j : E) (T u v : K)
    (l m l' m' : Bool) (hl : l.toNat+m.toNat = l'.toNat+m'.toNat)
    (h1 : l = true → takes M U i = false)
    (h2 : m = true → takes M (insert i U) j = false)
    (h3 : l' = true → takes M U j = false)
    (h4 : m' = true → takes M (insert j U) i = false) :
    reducedFactor T u v (takes M U i) l * reducedFactor T u v (takes M (insert i U) j) m =
      reducedFactor T u v (takes M U j) l' * reducedFactor T u v (takes M (insert j U) i) m' := by
  rw [reducedFactor_pair _ _ _ _ _ _ _ h1 h2,reducedFactor_pair _ _ _ _ _ _ _ h3 h4,
    adjacent_takes_sum M U i j,hl]

#print axioms adjacent_reducedFactor_collision
end KiwiLean.Speyer.Structure
