import KiwiLean.R412.SparsePartition
import KiwiLean.R412.PaddedSlots

/-!
# R412: the simultaneous dyadic array for (T8)

The grid slots use *base* edges, levels, partition numbers, and colors.
Each local chart reads its own edges exactly once. Unused colors simply
have empty cells. Thus different charts can read the same random grid.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation
open Shifts

variable {X G : Type*} {E : Type} {l M : ℕ}

def dyadic (j : Fin (l+4)) : ℝ := 2^j.val/8

private theorem scale_below (k : ℕ) {a : ℝ} (ha : 1/8 < a) (ht : a ≤ 2^k/8) :
    ∃ j : ℕ, j < k ∧ a ≤ 2*(2^j/8) ∧ 2^j/8 < a := by
  induction k with
  | zero => rw [pow_zero] at ht; exact False.elim (ha.not_ge ht)
  | succ k ih =>
    rcases le_or_gt a (2^k/8) with h|h
    · obtain ⟨j,hj,h₁,h₂⟩ := ih h
      exact ⟨j,by omega,h₁,h₂⟩
    rw [pow_succ] at ht
    exact ⟨k,by omega,by linarith,h⟩

theorem dyadic_choice {a : ℝ} (ha : 1/8 < a) (ht : a ≤ 2^l) :
    ∃ j : Fin (l+4), a ≤ 2*dyadic j ∧ dyadic j < a := by
  obtain ⟨j,hj,h₁,h₂⟩ := scale_below (l+3) ha (by rw [pow_add]; linarith)
  exact ⟨⟨j,by omega⟩,h₁,h₂⟩

abbrev Slots (X G : Type*) (l M : ℕ) := G × Fin (l+4) × Fin M × X

/-- A chart reads each local edge from its unique global channel. -/
structure Reader (X G E : Type*) where
  read : G → Option E
  base : E → G
  once : ∀ g e, read g = some e ↔ g = base e
  forbidden : E → Finset X
  initial : X → E → ℝ
  sign : E → ℝ
  unit : ∀ e, |sign e| = 1

variable [Fintype X] {D : PseudoMetricSpace X}

structure Series (D : PseudoMetricSpace X) (l M : ℕ) where
  pos : 0 < M
  color : Fin (l+4) → Fin M → X → X
  good : ∀ j, Partitions D (dyadic j) M (color j)

theorem series_exists (D : PseudoMetricSpace X) (l : ℕ) {k : ℕ}
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) : Nonempty (Series D l (4096*k)) := by
  have hh (j : Fin (l+4)) : ∃ c, Partitions D (dyadic j) (4096*k) c :=
    exists_partitions D (by unfold dyadic; positivity) hk hn
  choose c hc using hh
  exact ⟨⟨by omega,c,hc⟩⟩

namespace Series

variable (P : Series D l M) (R : Reader X G E)

def array : Cells X (Slots X G l M) E where
  D := D
  M := M
  M_one := by exact_mod_cast P.pos
  channel s := R.read s.1
  cell s := univ.filter (fun x => P.color s.2.1 s.2.2.1 x = s.2.2.2)
  scale s := dyadic s.2.1
  nn _ := by unfold dyadic; positivity
  forbidden := R.forbidden
  initial := R.initial
  sign := R.sign
  unit := R.unit

theorem covers {C₂ r : ℝ} (hC : 1 ≤ C₂) (hr : 1 ≤ r)
    (hd : ∀ x y, pdist D x y ≤ 2^l) (e : E) : (P.array R).covers e C₂ r := by
  intro x y h
  have hm : (1:ℝ) ≤ M := by exact_mod_cast P.pos
  have hp : (1:ℝ) ≤ (M:ℝ) * C₂ * r := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hm hC) hr
  change 40*((M:ℝ)*C₂)*r < pdist D x y at h
  obtain ⟨j,h₁,h₂⟩ := dyadic_choice (by linarith) (hd x y)
  obtain ⟨i,hi⟩ := (P.good j).2.1 x
  refine ⟨(R.base e,j,i,P.color j i x),(R.once _ _).mpr rfl,h₁,h₂,?_,?_⟩
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,hi u hu⟩
  · intro u hu
    exact ((P.good j).1 i x u (mem_filter.mp hu).2.symm).le

variable [Fintype G]

theorem overlap : (P.array R).overlap (((l+4:ℕ):ℝ)*M) := by
  intro x e
  let f (z : Fin (l+4) × Fin M) : Slots X G l M := (R.base e,z.1,z.2,P.color z.1 z.2 x)
  let S := univ.filter fun s => (P.array R).channel s = some e ∧ x ∈ (P.array R).cell s
  have hs : S ⊆ univ.image f := by
    rintro ⟨g,j,i,b⟩ h
    obtain ⟨_,hg,hb⟩ := mem_filter.mp h
    have hg' : g = R.base e := (R.once _ _).mp hg
    have hb' : P.color j i x = b := (mem_filter.mp hb).2
    exact mem_image.mpr ⟨(j,i),mem_univ _,by simp [f,hg',hb']⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  change (S.card:ℝ) ≤ _
  exact_mod_cast hh

end Series
end KiwiLean.R412.Perturbation
