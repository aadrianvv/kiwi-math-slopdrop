module

public import KiwiLean.Wave2_6Four
public import Mathlib.Data.Fintype.BigOperators

/-! Finite generators for the opposite-orthant lift in Wave 2.6. -/

@[expose] public section
namespace KiwiLean.Wave2_6

open Finset

abbrev ZLift (r : ℕ) := Point4 × (Fin r → ℤ)
abbrev RLift (r : ℕ) := (Fin 4 → ℝ) × (Fin r → ℝ)

/-- Cast the base and height coordinates into the real product space. -/
def liftEmbed {r : ℕ} (p : ZLift r) : RLift r :=
  (realPoint4 p.1, fun i => p.2 i)

theorem liftEmbed_injective {r : ℕ} : Function.Injective (@liftEmbed r) := by
  intro p q he
  apply Prod.ext
  · exact realPoint4_injective (congrArg Prod.fst he)
  · funext j
    have hj : (p.2 j : ℝ) = (q.2 j : ℝ) := congrFun (congrArg Prod.snd he) j
    exact_mod_cast hj

/-- The integral corners of the unit cube, including the origin. -/
def cubeCorners (r : ℕ) : Finset (Fin r → ℤ) :=
  univ.image (fun b : Fin r → Bool => fun i => if b i then 1 else 0)

def positiveCorners (r : ℕ) : Finset (Fin r → ℤ) := (cubeCorners r).erase 0

def negativeCorners (r : ℕ) : Finset (Fin r → ℤ) := (positiveCorners r).image Neg.neg

def baseGenerators (r : ℕ) : Finset (ZLift r) := V4.product {0}

def positiveGenerators (r : ℕ) (Qplus : Finset Point4) : Finset (ZLift r) :=
  Qplus.product (positiveCorners r)

def negativeGenerators (r : ℕ) (Qminus : Finset Point4) : Finset (ZLift r) :=
  Qminus.product (negativeCorners r)

/-- The base vertices at zero and both signed families of nonzero corner layers. -/
def liftGenerators (r : ℕ) (Qplus Qminus : Finset Point4) : Finset (ZLift r) :=
  baseGenerators r ∪ positiveGenerators r Qplus ∪ negativeGenerators r Qminus

def liftExtras (r : ℕ) : Finset (ZLift r) := E4.product {0}

noncomputable def liftHull (r : ℕ) (Qplus Qminus : Finset Point4) : Set (RLift r) :=
  convexHull ℝ (liftEmbed '' (↑(liftGenerators r Qplus Qminus) : Set (ZLift r)))

theorem liftHull_convex (r : ℕ) (Qplus Qminus : Finset Point4) :
    Convex ℝ (liftHull r Qplus Qminus) := convex_convexHull ℝ _

theorem liftEmbed_mem_liftHull_of_generator {r : ℕ} {Qplus Qminus : Finset Point4}
    {p : ZLift r} (hp : p ∈ liftGenerators r Qplus Qminus) :
    liftEmbed p ∈ liftHull r Qplus Qminus :=
  subset_convexHull ℝ _ ⟨p,hp,rfl⟩

/-- Each corner has only zero and one coordinates. -/
theorem mem_cubeCorners_iff {r : ℕ} {z : Fin r → ℤ} :
    z ∈ cubeCorners r ↔ ∀ i, z i = 0 ∨ z i = 1 := by
  rw [cubeCorners, mem_image]
  constructor
  · rintro ⟨b,_,rfl⟩ i
    cases hb : b i <;> simp [hb]
  · intro h
    let b (i : Fin r) : Bool := decide (z i = 1)
    refine ⟨b,mem_univ _,funext fun i => ?_⟩
    rcases h i with hi | hi <;> simp [b,hi]

theorem mem_positiveCorners_iff {r : ℕ} {z : Fin r → ℤ} :
    z ∈ positiveCorners r ↔ z ≠ 0 ∧ ∀ i, z i = 0 ∨ z i = 1 := by
  rw [positiveCorners, mem_erase, mem_cubeCorners_iff]

theorem mem_negativeCorners_iff {r : ℕ} {z : Fin r → ℤ} :
    z ∈ negativeCorners r ↔ z ≠ 0 ∧ ∀ i, z i = 0 ∨ z i = -1 := by
  rw [negativeCorners, mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hw₀,hw⟩ := mem_positiveCorners_iff.mp hw
    refine ⟨neg_ne_zero.mpr hw₀,fun i => ?_⟩
    rcases hw i with hi | hi <;> simp [hi]
  · rintro ⟨hz,hz'⟩
    refine ⟨-z,mem_positiveCorners_iff.mpr ⟨neg_ne_zero.mpr hz, fun i => ?_⟩,neg_neg _⟩
    rcases hz' i with hi | hi <;> simp [hi]


private theorem cornerCode_injective (r : ℕ) :
    Function.Injective (fun b : Fin r → Bool => fun i => if b i then (1 : ℤ) else 0) := by
  intro b c he
  funext i
  have hi := congrFun he i
  cases hb : b i <;> cases hc : c i <;> simp_all

theorem card_cubeCorners (r : ℕ) : (cubeCorners r).card = 2^r := by
  rw [cubeCorners, card_image_of_injective _ (cornerCode_injective r), card_univ]
  simp

theorem card_positiveCorners (r : ℕ) : (positiveCorners r).card = 2^r-1 := by
  rw [positiveCorners, card_erase_of_mem, card_cubeCorners]
  exact mem_cubeCorners_iff.mpr (by simp)

theorem card_negativeCorners (r : ℕ) : (negativeCorners r).card = 2^r-1 := by
  rw [negativeCorners, card_image_of_injective _ neg_injective, card_positiveCorners]

theorem disjoint_positiveCorners_negativeCorners (r : ℕ) :
    Disjoint (positiveCorners r) (negativeCorners r) := by
  refine disjoint_left.mpr (fun z hp hn => ?_)
  obtain ⟨hp₀,hp⟩ := mem_positiveCorners_iff.mp hp
  obtain ⟨_,hn⟩ := mem_negativeCorners_iff.mp hn
  apply hp₀
  funext i
  rcases hp i with hc | hc
  · exact hc
  · rcases hn i with hp | hp <;> omega

theorem disjoint_baseGenerators_positiveGenerators (r : ℕ) (Qplus : Finset Point4) :
    Disjoint (baseGenerators r) (positiveGenerators r Qplus) := by
  refine disjoint_left.mpr (fun p hb hp => ?_)
  exact (mem_positiveCorners_iff.mp (mem_product.mp hp).2).1
    (mem_singleton.mp (mem_product.mp hb).2)

theorem disjoint_baseGenerators_negativeGenerators (r : ℕ) (Qminus : Finset Point4) :
    Disjoint (baseGenerators r) (negativeGenerators r Qminus) := by
  refine disjoint_left.mpr (fun p hb hn => ?_)
  exact (mem_negativeCorners_iff.mp (mem_product.mp hn).2).1
    (mem_singleton.mp (mem_product.mp hb).2)

theorem disjoint_positiveGenerators_negativeGenerators (r : ℕ) (Qplus Qminus : Finset Point4) :
    Disjoint (positiveGenerators r Qplus) (negativeGenerators r Qminus) :=
  disjoint_left.mpr fun _ hp hn => (disjoint_left.mp (disjoint_positiveCorners_negativeCorners r))
    (mem_product.mp hp).2 (mem_product.mp hn).2

theorem mem_liftExtras_iff {r : ℕ} {p : ZLift r} :
    p ∈ liftExtras r ↔ p.1 ∈ E4 ∧ p.2 = 0 := by
  rw [liftExtras, product_eq_sprod, mem_product, mem_singleton]

theorem disjoint_liftGenerators_liftExtras (r : ℕ) (Qplus Qminus : Finset Point4) :
    Disjoint (liftGenerators r Qplus Qminus) (liftExtras r) := by
  refine disjoint_left.mpr fun p hp he => ?_
  obtain ⟨hE,h0⟩ := mem_liftExtras_iff.mp he
  rcases mem_union.mp hp with hu | hn
  · rcases mem_union.mp hu with hb | hp
    · exact (disjoint_left.mp disjoint_V4_E4) (mem_product.mp hb).1 hE
    · exact (mem_positiveCorners_iff.mp (mem_product.mp hp).2).1 h0
  · exact (mem_negativeCorners_iff.mp (mem_product.mp hn).2).1 h0

theorem card_liftExtras (r : ℕ) : (liftExtras r).card = 5 := by
  simp [liftExtras, card_E4]

/-- The 37 base vertices and both sets of 16 vertices in each nonzero signed
layer have the exact claimed count in dimension (r + 4). -/
theorem card_liftGenerators (r : ℕ) {Qplus Qminus : Finset Point4}
    (hQplus : Qplus.card = 16) (hQminus : Qminus.card = 16) :
    (liftGenerators r Qplus Qminus).card = 2^(r+5)+5 := by
  rw [liftGenerators, card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_baseGenerators_negativeGenerators r Qminus,
      disjoint_positiveGenerators_negativeGenerators r Qplus Qminus⟩),
    card_union_of_disjoint (disjoint_baseGenerators_positiveGenerators r Qplus)]
  simp only [baseGenerators, positiveGenerators, negativeGenerators, product_eq_sprod, card_product, card_singleton,
    mul_one, card_V4, hQplus, hQminus, card_positiveCorners, card_negativeCorners, pow_add]
  norm_num
  have hp : 0 < (2 : ℕ)^r := pow_pos (by decide) _
  omega

theorem card_liftGenerators_union_extras (r : ℕ) {Qplus Qminus : Finset Point4}
    (hQplus : Qplus.card = 16) (hQminus : Qminus.card = 16) :
    (liftGenerators r Qplus Qminus ∪ liftExtras r).card = 2^(r+5)+10 := by
  rw [card_union_of_disjoint (disjoint_liftGenerators_liftExtras r Qplus Qminus),
    card_liftGenerators r hQplus hQminus, card_liftExtras]

#print axioms card_liftGenerators
#print axioms disjoint_liftGenerators_liftExtras

end KiwiLean.Wave2_6
