module

public import KiwiLean.S0125.Balancing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace KiwiLean.S0125

noncomputable section

def energy (q a d : ℤ) : ℤ × ℤ :=
  (affineA q * a ^ 2 - q ^ 2 * a * d, 2 * (q - 1) * a * d - q * d ^ 2)

def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - y.1 * x.2

def relationV (q : ℤ) : ℤ := 7 * q ^ 3 - 53 * q ^ 2 - 85 * q + 44
def relationShared (q : ℤ) : ℤ := q ^ 2 + 9 * q - 4
def relationW (q : ℤ) : ℤ := 12 * q ^ 2 + 10 * q - 6

def positiveCountOne (q : ℤ) : ℤ := balancingCountOne q + q ^ 3 * relationV q
def positiveCountTwo (q : ℤ) : ℤ := balancingCountTwo q + q ^ 3 * relationShared q
def positiveCountThree (q : ℤ) : ℤ := balancingCountThree q + q ^ 3 * relationShared q
def positiveCountFour (q : ℤ) : ℤ := q ^ 3 * relationW q

lemma det_zero_combination (U V W : ℤ × ℤ) :
    det V W • U + det W U • V + det U V • W = 0 := by
  apply Prod.ext <;> simp [det, Prod.smul_fst, Prod.smul_snd] <;> ring

lemma energy_relation (q : ℤ) :
    relationV q • energy q 1 2 + relationShared q • energy q 1 3 +
      relationShared q • energy q 2 5 + relationW q • energy q 2 3 = 0 := by
  apply Prod.ext <;> simp [energy, relationV, relationShared, relationW, affineA] <;> ring

lemma relationV_pos {q : ℤ} (hq : 10 ≤ q) : 0 < relationV q := by
  unfold relationV
  nlinarith [sq_nonneg q, sq_nonneg (q - 10)]

lemma relationShared_pos {q : ℤ} (hq : 10 ≤ q) : 0 < relationShared q := by
  unfold relationShared
  nlinarith

lemma relationW_pos {q : ℤ} (hq : 10 ≤ q) : 0 < relationW q := by
  unfold relationW
  nlinarith

lemma positiveCountOne_nonneg {q : ℤ} (hq : 10 ≤ q) : 0 ≤ positiveCountOne q := by
  have hq2 : 100 ≤ q ^ 2 := by nlinarith
  have hq3 : 1000 ≤ q ^ 3 := by
    calc
      1000 = 10 * 100 := by norm_num
      _ ≤ q * q ^ 2 := mul_le_mul hq hq2 (by norm_num) (by linarith)
      _ = q ^ 3 := by ring
  have hq5 : 100000 ≤ q ^ 5 := by
    calc
      100000 = 100 * 1000 := by norm_num
      _ ≤ q ^ 2 * q ^ 3 := mul_le_mul hq2 hq3 (by norm_num) (by positivity)
      _ = q ^ 5 := by ring
  have hcoef : q ^ 2 ≤ relationV q := by
    unfold relationV
    nlinarith [sq_nonneg q, sq_nonneg (q - 10)]
  have hprod : q ^ 5 ≤ q ^ 3 * relationV q := by
    calc
      q ^ 5 = q ^ 3 * q ^ 2 := by ring
      _ ≤ q ^ 3 * relationV q :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
  unfold positiveCountOne balancingCountOne balancingU balancingV balancingW
  nlinarith

lemma positiveCountTwo_nonneg {q : ℤ} (hq : 10 ≤ q) : 0 ≤ positiveCountTwo q := by
  have hq2 : 100 ≤ q ^ 2 := by nlinarith
  have hq3 : 1000 ≤ q ^ 3 := by
    calc
      1000 = 10 * 100 := by norm_num
      _ ≤ q * q ^ 2 := mul_le_mul hq hq2 (by norm_num) (by linarith)
      _ = q ^ 3 := by ring
  have hq5 : 100000 ≤ q ^ 5 := by
    calc
      100000 = 100 * 1000 := by norm_num
      _ ≤ q ^ 2 * q ^ 3 := mul_le_mul hq2 hq3 (by norm_num) (by positivity)
      _ = q ^ 5 := by ring
  have hcoef : q ^ 2 ≤ relationShared q := by
    unfold relationShared
    nlinarith
  have hprod : q ^ 5 ≤ q ^ 3 * relationShared q := by
    calc
      q ^ 5 = q ^ 3 * q ^ 2 := by ring
      _ ≤ q ^ 3 * relationShared q :=
        mul_le_mul_of_nonneg_left hcoef (by positivity)
  unfold positiveCountTwo balancingCountTwo balancingU balancingV balancingW
  nlinarith

lemma positiveCountThree_nonneg {q : ℤ} (hq : 10 ≤ q) : 0 ≤ positiveCountThree q := by
  have hshare := relationShared_pos hq
  unfold positiveCountThree
  apply add_nonneg
  · unfold balancingCountThree balancingU balancingV balancingW
    nlinarith
  · exact mul_nonneg (pow_nonneg (by linarith) _) hshare.le

lemma positiveCountFour_nonneg {q : ℤ} (hq : 10 ≤ q) : 0 ≤ positiveCountFour q := by
  have hW := relationW_pos hq
  unfold positiveCountFour
  exact mul_nonneg (pow_nonneg (by linarith) _) hW.le

lemma balancingCounts_target (q : ℤ) :
    affineA q * (balancingCountOne q + balancingCountTwo q + 4 * balancingCountThree q) -
        q ^ 2 * (2 * balancingCountOne q + 3 * balancingCountTwo q +
          10 * balancingCountThree q) = -1 ∧
      2 * (q - 1) * (2 * balancingCountOne q + 3 * balancingCountTwo q +
          10 * balancingCountThree q) -
        q * (4 * balancingCountOne q + 9 * balancingCountTwo q +
          25 * balancingCountThree q) = 0 := by
  obtain ⟨h1, h2, h3⟩ := balancing_aggregates q
  obtain ⟨ht1, ht2⟩ := balancing_target q
  constructor
  · linear_combination affineA q * h1 - q ^ 2 * h2 + ht1
  · linear_combination 2 * (q - 1) * h2 - q * h3 + ht2

lemma positiveCounts_target (q : ℤ) :
    affineA q * (positiveCountOne q + positiveCountTwo q + 4 * positiveCountThree q +
        4 * positiveCountFour q) -
      q ^ 2 * (2 * positiveCountOne q + 3 * positiveCountTwo q +
        10 * positiveCountThree q + 6 * positiveCountFour q) = -1 ∧
    2 * (q - 1) * (2 * positiveCountOne q + 3 * positiveCountTwo q +
        10 * positiveCountThree q + 6 * positiveCountFour q) -
      q * (4 * positiveCountOne q + 9 * positiveCountTwo q +
        25 * positiveCountThree q + 9 * positiveCountFour q) = 0 := by
  obtain ⟨h1, h2⟩ := balancingCounts_target q
  have hr := energy_relation q
  have hr1 := congrArg Prod.fst hr
  have hr2 := congrArg Prod.snd hr
  simp [energy] at hr1 hr2
  constructor
  · dsimp [positiveCountOne, positiveCountTwo, positiveCountThree, positiveCountFour]
    linear_combination h1 + q ^ 3 * hr1
  · dsimp [positiveCountOne, positiveCountTwo, positiveCountThree, positiveCountFour]
    linear_combination h2 + q ^ 3 * hr2

end

end KiwiLean.S0125
