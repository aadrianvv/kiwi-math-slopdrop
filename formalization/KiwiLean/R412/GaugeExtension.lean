import KiwiLean.R412.CoreSystem
import KiwiLean.R412.HostWitness

/-!
# R412: the extension variables and both LP dimensions

Use an embedding of the core and its auxiliary columns into an
arbitrary larger array. Any bounded array satisfying the unencoded
rows can be changed just in the auxiliary columns to satisfy every
encoded inequality, including the global box.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

abbrev GaugeIndex (X I : Type*) (N : ℕ) :=
  Fin (N+1) × Option (Fin (N+1) × X) × I

abbrev PackIndex (X I : Type*) (N : ℕ) := CoreIndex X N ⊕ GaugeIndex X I N

def packSize (n l N : ℕ) := coreSize n N + (N+1) * (((N+1)*n+1)*l)

def rowSize (n l N m : ℕ) :=
  let d := (n*n+n*n)+(n+(n*n+n*(n*n)))
  let g := (l+l)+(l*(n*n)+1)
  (m+m)+((N+1)*(d+(n*n+(n+g)))+((N+1)*((N+1)*n))*(d+(n*n+g)))

variable {X I : Type*} {N m L : ℕ} {A : Family I X}

theorem pack_card [Fintype X] [Fintype I] :
    Fintype.card (PackIndex X I N) = packSize (Fintype.card X) (Fintype.card I) N := by
  simp [PackIndex,GaugeIndex,packSize,coreSize,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option]

theorem row_card [Fintype X] [Fintype I] :
    Fintype.card (Tests.Blocks I X N m) = rowSize (Fintype.card X) (Fintype.card I) N m := by
  simp [Tests.Blocks,Tests.LevelRows,Tests.EarlierRows,Tests.MetricIndex,Tests.GaugeRows,rowSize,
    Fintype.card_sum,Fintype.card_prod]

def packIndices (X I : Type*) [Fintype X] [Fintype I] (N : ℕ) :
    PackIndex X I N ↪ Fin (packSize (Fintype.card X) (Fintype.card I) N) :=
  (Fintype.equivFinOfCardEq pack_card).toEmbedding

namespace Pack

variable (J : PackIndex X I N ↪ Fin m)

def raw : CoreIndex X N ↪ Fin m := ⟨fun i => J (.inl i),
  fun _ _ h => Sum.inl.inj (J.injective h)⟩

def aux : GaugeIndex X I N ↪ Fin m := ⟨fun i => J (.inr i),
  fun _ _ h => Sum.inr.inj (J.injective h)⟩

abbrev coor := coreCoordinates (raw J)
def slots : GaugeSlots X I N m := fun j p i => aux J (j,p,i)

theorem disjoint (i : CoreIndex X N) : raw J i ∉ Set.range (aux J) := by
  rintro ⟨j,h⟩
  have he : (Sum.inr j : PackIndex X I N) = .inl i := J.injective h
  contradiction

variable {G : SimpleGraph X} {z : I → X} {s : ℕ → ℚ} {K : ℚ} {v : Fin m → ℝ}

theorem extend_gauge (h : Uniform A L) (hv : ∀ i, |v i| ≤ 2)
    (H : (coor J).BaseRows v G A z N (fun j => (s j:ℝ)) K) :
    ∃ w, (∀ i ∉ Set.range (aux J), w i = v i) ∧
      (Tests.blocks G A z (coor J) (slots J) s K L).Holds w := by
  let d := coor J
  have cap (j i : Fin (N+1)) (c : X) (hi : i < j) (x y : X) : d.χ v j i c x y ≤ 1 :=
    (H.dominated j (Nat.le_of_lt_succ j.isLt) i hi c x y).trans
      (H.cap j (Nat.le_of_lt_succ j.isLt) x y)
  choose a ha using fun j : Fin (N+1) =>
    (H.pay j (Nat.le_of_lt_succ j.isLt)).exists_gauge (H.cap j (Nat.le_of_lt_succ j.isLt))
  choose b hb using fun (j i : Fin (N+1)) (c : X) (hi : i < j) =>
    (H.extra_pay j (Nat.le_of_lt_succ j.isLt) i hi c).exists_gauge (cap j i c hi)
  let g : GaugeIndex X I N → ℝ
    | (j,none,t) => a j t
    | (j,some (i,c),t) => if hi : i < j then b j i c hi t else 0
  have hg (p : GaugeIndex X I N) : g p ∈ Set.Icc (0:ℝ) 1 := by
    rcases p with ⟨j,_|⟨i,c⟩,t⟩
    · exact (ha j).range t
    · by_cases hi : i < j
      · simpa only [g,dite_eq_left hi] using (hb j i c hi).range t
      · simp [g,hi]
  let w := Function.extend (aux J) g v
  have he : ∀ i ∉ Set.range (aux J), w i = v i := fun _ h => Function.extend_apply' _ _ _ h
  have hw : ∀ p, w (aux J p) = g p := (aux J).injective.extend_apply _ _
  have hs (j : ℕ) : d.σ w j = d.σ v j :=
    funext fun _ => funext fun _ => he _ (disjoint J _)
  have hc (j i : ℕ) (c : X) : d.χ w j i c = d.χ v j i c :=
    funext fun _ => funext fun _ => he _ (disjoint J _)
  refine ⟨w,he,?_⟩
  rw [Tests.blocks,Tests.holds_merge,Tests.holds_box,Tests.holds_merge,Tests.holds_each,
    Tests.holds_each]
  refine ⟨fun i => ?_,fun j => ?_,?_⟩
  · by_cases hi : i ∈ Set.range (aux J)
    · obtain ⟨p,rfl⟩ := hi
      rw [hw,abs_of_nonneg (hg p).1]
      exact (hg p).2.trans (by norm_num)
    · rw [he i hi]
      exact hv _
  · rw [Tests.holds_current G z d _ s K h,hs]
    have hj := Nat.le_of_lt_succ j.isLt
    refine ⟨⟨H.metric j hj,H.cap j hj⟩,H.edge j hj,H.volume j hj,?_⟩
    simp only [slots,hw,g]
    exact ha j
  · rintro ⟨j,i,c⟩
    rw [Tests.holds_earlier d _ s K h,hc,hs]
    intro hi
    have hj := Nat.le_of_lt_succ j.isLt
    refine ⟨⟨H.extra_metric j hj i hi c,cap j i c hi⟩,H.dominated j hj i hi c,?_⟩
    simp only [slots,hw,g,dite_eq_left hi]
    exact hb j i c hi

end Pack
end KiwiLean.R412.Adaptive
