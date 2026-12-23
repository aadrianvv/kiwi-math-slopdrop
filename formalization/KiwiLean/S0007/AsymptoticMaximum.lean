import KiwiLean.S0007.CanonicalBarbell
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Aldous–Fill Open Problem 6.13(a), including the explicit attained
finite maximum and an effective error uniform in all connected graphs. -/
namespace KiwiLean.S0007
noncomputable section
open Filter Asymptotics Electrical
open scoped Classical Topology

/-- The actual Kemeny values of connected simple graphs on n specified
vertices, over all actual starting vertices. -/
def kemenyValues (n : ℕ) : Set ℝ := {z | ∃ (G : SimpleGraph (Fin n)) (dG : DecidableRel G.Adj)
  (hG : G.Connected) (x : Fin n), z=randomTarget (@ofGraph _ _ _ G dG hG) x}

def kemenyMaximum (n : ℕ) : ℝ := sSup (kemenyValues n)

/-- It is a maximum, not merely a supremum or an abstract optimizer. -/
theorem kemenyMaximum_attained {n : ℕ} (hn : 2≤n) :
    ∃ (G : SimpleGraph (Fin n)) (dG : DecidableRel G.Adj) (hG : G.Connected) (x : Fin n),
      @IsGlobalKemenyMaximizer _ _ _ G dG hG x ∧ kemenyMaximum n=randomTarget (@ofGraph _ _ _ G dG hG) x := by
  classical
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨G,dG,hG,hm⟩ := exists_global_kemeny_maximizer x
  let : DecidableRel G.Adj := dG
  refine ⟨G,dG,hG,x,hm,?_⟩
  change sSup (kemenyValues n)=_
  apply IsGreatest.csSup_eq
  refine ⟨⟨G,dG,hG,x,rfl⟩,?_⟩
  rintro z ⟨T,dT,hT,y,rfl⟩
  exact (randomTarget_independent (@ofGraph _ _ _ T dT hT) y x).le.trans (hm T dT hT)

private lemma sqrt_threshold_error {n : ℝ} (hn : 1≤n) :
    let h := ⌈Real.sqrt n⌉₊
    0<h ∧ n^2*(h:ℝ)+25*n^3/(8*(h:ℝ))≤6*(n^2*Real.sqrt n) := by
  let z := Real.sqrt n
  let h := ⌈z⌉₊
  have rp : 0<n := by linarith
  have zp : 0<z := Real.sqrt_pos.mpr rp
  have ze : z^2=n := Real.sq_sqrt rp.le
  have z1 : 1≤z := (sq_le_sq₀ (by norm_num) zp.le).mp (by rw [ze,one_pow];exact hn)
  have zh : z≤h := Nat.le_ceil _
  have hz : (h:ℝ)≤z+1 := (Nat.ceil_lt_add_one zp.le).le
  have hp : (0:ℝ)<h := zp.trans_le zh
  have small : n^3/(h:ℝ) ≤ n^2*z := by
    apply (div_le_iff₀ hp).mpr
    have zz := mul_le_mul_of_nonneg_left zh zp.le
    have zz' : n≤z*h := by nlinarith only [zz,ze]
    have w := mul_le_mul_of_nonneg_left zz' (sq_nonneg n)
    nlinarith only [w]
  have rate := mul_le_mul_of_nonneg_left hz (sq_nonneg n)
  have rate' := mul_le_mul_of_nonneg_left z1 (sq_nonneg n)
  change 0<h ∧ n^2*(h:ℝ)+25*n^3/(8*(h:ℝ))≤6*(n^2*z)
  refine ⟨by exact_mod_cast hp,?_⟩
  rw [show 25*n^3/(8*(h:ℝ))=(25/8:ℝ)*(n^3/(h:ℝ)) by ring]
  nlinarith only [small,rate,rate',sq_nonneg n]

/-- The matching upper half is uniform on every finite connected graph;
no transport to an abstract numeric maximum or optimizer is required. -/
theorem arbitrary_graph_sqrt_error_upper {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (x : V) :
    let n : ℝ := Fintype.card V
    randomTarget (ofGraph G hG) x≤n^3/54+6*(n^2*Real.sqrt n) := by
  let n : ℝ := Fintype.card V
  obtain ⟨hp,he⟩ := sqrt_threshold_error (n:=n) (by dsimp [n];exact_mod_cast (Nat.one_le_of_lt (Fintype.card_pos : 0<Fintype.card V)))
  have hk := arbitrary_graph_threshold_upper G hG x _ hp
  change randomTarget (ofGraph G hG) x≤n^3/54+6*(n^2*Real.sqrt n)
  linarith only [hk,he]

/-- For every order n≥18 the achieved maximum lies within 6 n² sqrt(n)
of n³/54, without assuming that any maximizing graph is a barbell. -/
theorem kemenyMaximum_error {n : ℕ} (hn : 18≤n) :
    |kemenyMaximum n-(n:ℝ)^3/54|≤6*((n:ℝ)^2*Real.sqrt n) := by
  obtain ⟨G,dG,hG,x,hm,eq⟩ := kemenyMaximum_attained (by omega : 2≤n)
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  let : DecidableRel G.Adj := dG
  have high := arbitrary_graph_sqrt_error_upper G hG x
  have low := true_maximizer_comparison_lower G hG x (by simpa using hn) hm
  rw [←eq,Fintype.card_fin] at high low
  have z1 : (1:ℝ)≤Real.sqrt n := (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
    rw [Real.sq_sqrt (Nat.cast_nonneg _),one_pow]; exact_mod_cast (show 1≤n by omega))
  have rate := mul_le_mul_of_nonneg_left z1 (sq_nonneg (n:ℝ))
  rw [abs_le];exact ⟨by nlinarith only [low,rate,sq_nonneg (n:ℝ)],by linarith only [high]⟩

/-- The manuscript's exact O(n^(5/2)) assertion, for the attained maximum
over every simple connected graph on the given order. -/
theorem aldous_fill_asymptotic_kemeny_maximum :
    (fun n : ℕ ↦ kemenyMaximum n-(n:ℝ)^3/54) =O[atTop]
      (fun n : ℕ ↦ (n:ℝ)^(5/2:ℝ)) := by
  refine isBigO_iff.mpr ⟨6,eventually_atTop.mpr ⟨18,fun n hn ↦ ?_⟩⟩
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have eq : (n:ℝ)^(5/2:ℝ)=(n:ℝ)^2*Real.sqrt n := by
    rw [show (5/2:ℝ)=(2:ℝ)+1/2 by norm_num,Real.rpow_add np,Real.sqrt_eq_rpow]
    norm_num
  simp only [Real.norm_eq_abs,eq,abs_of_nonneg (mul_nonneg (sq_nonneg (n:ℝ)) (Real.sqrt_nonneg _))]
  exact kemenyMaximum_error hn

#print axioms kemenyMaximum_attained
#print axioms aldous_fill_asymptotic_kemeny_maximum
end
end KiwiLean.S0007
