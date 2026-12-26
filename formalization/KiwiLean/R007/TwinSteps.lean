import KiwiLean.R007.ProbeIteration
import KiwiLean.R007.ComparisonPower

/-! # Coupling the two exact-size sign tests

Row dominance and reverse column dominance cancel the unequal Durfee
square contributions. Each common cut is therefore an inequality on
the difference of the two signed paths, with independent signs.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Twin
open Finset Filter Real SideCLT
open scoped Classical

abbrev Pair (n : ℕ) := atArea n × atArea n
abbrev bits (n : ℕ) := Bits (n.sqrt+n.sqrt)
def index (n : ℕ) : Fin (n.sqrt+n.sqrt) → ℕ :=
  Fin.append (@Fin.val n.sqrt) (@Fin.val n.sqrt)
def increment {n : ℕ} (u : Pair n) : Fin (n.sqrt+n.sqrt) → ℝ :=
  Fin.append (fun i => -(weightedStep u.1 i:ℝ)) (fun i => (weightedStep u.2 i:ℝ))

theorem twin_sq {n : ℕ} (u : Pair n) (w : ℕ → ℝ) :
    (∑ i, Probe.steps (index n) increment u w i ^ 2) =
      (∑ i, steps u.1 w i ^ 2) + (∑ i, steps u.2 w i ^ 2) := by
  rw [Fin.sum_univ_add]
  simp only [mul_neg,neg_sq,index,increment,Probe.steps,steps,Fin.append_left,Fin.append_right]

theorem controlled {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C) :
    Probe.Controlled (index n) increment n (2*C) (partCount n ^ 2) := by
  have hp := partCount_pos n
  refine ⟨?_,by positivity,?_,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,area_count_eq,pow_two]
  · intro w
    simp_rw [twin_sq]
    rw [Fintype.sum_prod_type]
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,area_count_eq]
    linear_combination 2 * partCount n * steps_sq hc h w
  · intro L J D K R hj hk hr hd ht hl
    let w := windowW D (D+K) R
    have hu (z : Pair n) : Probe.underpowered (index n) increment w L z →
        underpowered w L z.1 := by
      unfold Probe.underpowered underpowered
      rw [twin_sq]
      exact fun he => lt_of_le_of_lt (le_add_of_nonneg_right
        (sum_nonneg (fun _ _ => sq_nonneg _))) he
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun z _ => yes_mono (hu z)))
      (Nat.cast_nonneg J)).trans
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,area_count_eq]
    have hw := weak_count hc h hj hk hr hd ht hl
    have hpos : 0 ≤ 3 * C * exp 2 * partCount n ^ 2 := by positivity
    unfold w
    linear_combination partCount n * hw + hpos

def turn {n : ℕ} (b : bits n) : Pair n ≃ Pair n :=
  (shuffle (fun i => b (i.castAdd n.sqrt))).prodCongr (shuffle (fun i => b (i.natAdd n.sqrt)))

def long {n : ℕ} (R : ℕ) (u : Pair n) := R ≤ u.1.val.d ∧ R ≤ u.2.val.d
def valid {n : ℕ} (R : ℕ) (u : Pair n) (b : bits n) := long R u ∧ codeDominates (turn b u)

theorem signed_path {n : ℕ} (u : Pair n) (b : bits n) (k : ℕ) :
    let x := (turn b u).1.val.counts
    let y := (turn b u).2.val.counts
    bitSum (Probe.steps (index n) increment u (cutW k)) b =
      ((cappedMass k y.2:ℝ) - cappedMass k y.1) - ((cappedMass k x.2:ℝ) - cappedMass k x.1) := by
  have he (v : atArea n) (c : Bits n.sqrt) :
      let z := (shuffle c v).val.counts
      (cappedMass k z.2:ℝ) - cappedMass k z.1 = bitSum (steps v (cutW k)) c := by
    change (cappedMass k (scramble c v).val.counts.2:ℝ) - cappedMass k (scramble c v).val.counts.1 = _
    simpa only [bitSum,steps,cutW,signStep,apply_ite Int.cast,Int.cast_neg,mul_ite,mul_neg]
      using weighted_cuts v c k
  have he1 : (turn b u).1 = shuffle (fun i => b (i.castAdd n.sqrt)) u.1 := rfl
  have he2 : (turn b u).2 = shuffle (fun i => b (i.natAdd n.sqrt)) u.2 := rfl
  dsimp only
  rw [he1,he2]
  rw [he,he,sub_eq_neg_add,bitSum,Fin.sum_univ_add,bitSum,bitSum,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    cases hi : b (i.castAdd n.sqrt) <;>
      simp [index,increment,Probe.steps,steps,Fin.append_left]
  simp only [index,increment,Probe.steps,steps,Fin.append_right]

theorem sign_condition {n R : ℕ} (k : ℕ) (hk : k ≤ R) (u : Pair n) (b : bits n)
    (hu : valid R u b) : 0 ≤ bitSum (Probe.steps (index n) increment u (cutW k)) b := by
  let x := (turn b u).1.val
  let y := (turn b u).2.val
  have he : x.area = y.area := Eq.trans (turn b u).1.property (Eq.symm (turn b u).2.property)
  have hc := (pair_array_comparison x y he).mp hu.2
  have hx : k ≤ x.d := hk.trans hu.1.1
  have hy : k ≤ y.d := hk.trans hu.1.2
  have hxy := hx.trans (le_max_left x.d y.d)
  have ha := hc.1 k hxy
  have hb := hc.2 k hxy
  simp only [DurfeeCode.rowTest,DurfeeCode.colTest,ite_eq_left hx,ite_eq_left hy] at ha hb
  rw [signed_path]
  have hw : (cappedMass k x.counts.2:ℝ) + cappedMass k y.counts.1 ≤
      cappedMass k y.counts.2 + cappedMass k x.counts.1 := by
    exact_mod_cast (show cappedMass k x.counts.2 + cappedMass k y.counts.1 ≤
      cappedMass k y.counts.2 + cappedMass k x.counts.1 by omega)
  dsimp only [x,y] at hw
  linarith only [hw]

#print axioms controlled
#print axioms sign_condition
end KiwiLean.R007.Switch.Twin
