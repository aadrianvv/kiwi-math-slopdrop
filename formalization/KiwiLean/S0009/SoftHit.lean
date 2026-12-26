import KiwiLean.S0009.UpperCost

/-! A tolerated additive deficit is useful when comparing the walk
with continuous occupation densities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

def SoftHit (n : ℕ) (x : ℝ) : Set Path :=
  {p | ∃ z : ℤ, x*√n ≤ z ∧ 0 < visits p n z ∧
    ∀ y, (visits p n y:ℝ) ≤ visits p n z + √n/(2*x)}

lemma softHit_meas (n : ℕ) (x : ℝ) : MeasurableSet (SoftHit n x) := by
  have V (y : ℤ) : Measurable (fun p : Path => (visits p n y:ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (visits_meas _ _)
  simp only [SoftHit,ofPred_exists,ofPred_and,ofPred_forall]
  exact MeasurableSet.iUnion fun z => (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (visits_meas n z)).inter (MeasurableSet.iInter
      fun y => measurableSet_le (V y)
        ((V z).add_const _)))

def SoftWord (n : ℕ) (x : ℝ) :=
  duration n ∩ {w | ∃ p, Matches w p ∧ p ∈ SoftHit n x}

lemma Simple.soft_words {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (n : ℕ) (x : ℝ) :
    μ.real (SoftHit n x) ≤ fairCoin.law.real (SoftWord n x) := by
  have B : SoftWord n x ⊆ duration n := inter_subset_left
  rw [measureReal_def,measureReal_def,←S.cylinders_price 0 B]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [S.has_word 0 n] with p hp
  intro h
  obtain ⟨w,hw,q⟩ := hp
  have E : shift p 0 = p := funext fun _ => by simp [shift]
  exact mem_iUnion.mpr ⟨⟨w,hw,shift p 0,q,by rwa [E]⟩,q⟩

lemma soft_covered {n k : ℕ} {x : ℝ} (kp : 0 < k)
    (p : ∀ z : ℤ, x*√n ≤ z → (k:ℤ) ≤ z) :
    SoftWord n x ⊆ join (pass k) univ := by
  rintro w ⟨l,q,hw,z,hz,g,_⟩
  have K := p z hz
  have L : w.length = n := l
  have D : 0 < localCount w z := by
    rw [←L,hw.count_eq,ite_eq_right (by omega),add_zero] at g
    exact g
  obtain ⟨a,ha,b,rfl⟩ := tick_split (k := 1) (S := {z}) D
  obtain ⟨r,hr,c,rfl⟩ := crosses (w := a) (z := k)
    (Or.inl ⟨by omega,by rw [(tick_one.mp ha).2];exact K⟩)
  exact ⟨r,hr,c++b,mem_univ _,by simp⟩

namespace Tilt
variable (V : Tilt)

lemma soft_contest {a b n : ℕ} (p : 0 < a) {x : ℝ} (q : ∀ z : ℤ, x*√n ≤ z → (↑(a+b:ℕ):ℤ) ≤ z)
    (sp : V.speed ≤ 1/2) (heat : V.speed*√n = x) (xp : 0 < x)
    (w : Word) (hw : w ∈ pass a) (v : Word) (hv : v ∈ pass b) (t : Word)
    (hit : w++v++t ∈ SoftWord n x) : (w,t) ∈ V.Contest := by
  have E : w++v ∈ pass ↑(a+b:ℕ) := by
    rw [Nat.cast_add,pass_add (Or.inl ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩)]
    exact ⟨w,hw,v,hv,rfl⟩
  have L : (w++v++t).length = n := hit.1
  obtain ⟨_,path,m,z,hz,_,G⟩ := hit
  have g := q z hz
  intro y
  have Z : 0 < z := by omega
  have A : localCount w y ≤ visits path w.length y := by
    rw [m.left.left.count_eq]
    omega
  have W : w.length ≤ n := by rw [←L,List.length_append,List.length_append];omega
  have B := (Nat.cast_le.mpr (A.trans (visits_mono path W y))).trans (G y)
  rw [←L,m.count_eq,ite_eq_right Z.ne',add_zero,localCount_append,L,Nat.cast_add] at B
  have C : (localCount (w++v) z:ℝ) ≤ 1 := by exact_mod_cast pass_hits_once (by omega) E g
  refine ⟨z-tip (w++v),?_⟩
  have D := mul_le_mul_of_nonneg_left B V.speed_pos.le
  have R : V.speed*(√n/(2*x)) = 1/2 := by rw [←mul_div_assoc,heat];field_simp
  change V.speed*localCount w y ≤ V.speed*localCount t _ + 1
  linarith [mul_le_mul_of_nonneg_left C V.speed_pos.le]

end Tilt
end KiwiLean.S0009
