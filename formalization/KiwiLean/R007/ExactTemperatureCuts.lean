import KiwiLean.R007.ExactTemperatureArray
import KiwiLean.R007.ExactRelativeMargin
/-! Bind the exponential common-temperature perturbation to both genuine
Boltzmann arrays. On one sample the bounded, centered errors control ALL
positive partition cuts at once; no union over coordinates inside a cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal NNReal Classical

def hwgt (k : ℕ) {d : ℕ} (i:Fin d) : ℝ := ((min k (i.val+1):ℕ):ℝ)/(k:ℝ)
theorem hwgt_small (k:ℕ) {d:ℕ} (i:Fin d) : |hwgt k i| ≤ 1 := by
  by_cases hk:k=0
  · simp [hwgt,hk]
  have P:(0:ℝ)<k:=by exact_mod_cast Nat.pos_of_ne_zero hk
  unfold hwgt
  rw [abs_of_nonneg (by positivity),div_le_iff₀ P,one_mul]
  exact_mod_cast min_le_left k (i.val+1)

def decoded (M:ℝ) {d:ℕ} (z:Fin d→ℝ×ℝ) : ArrayPair d :=
  (fun i=>rounded (((i.val:ℝ)+1)/M) (z i).1,fun i=>rounded (((i.val:ℝ)+1)/M) (z i).2)

theorem row_actual (M:ℝ) (p:0<M) (d:ℕ) :
    MeasurePreserving (decoded M (d:=d)) (pairedRow d) (pairLaw (boltzTilt M p) d) := by
  let f (z:Fin d→ℝ) (i:Fin d):=rounded (((i.val:ℝ)+1)/M) (z i)
  have he : MeasurePreserving f (expNoise d) (wingLaw (boltzTilt M p) d) := by
    refine ⟨by fun_prop,?_⟩
    have H:=boltzmann_round_coupling M p 0 d
    simpa [f,wingLaw,blockLaw] using H
  exact (he.prod he).comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) (fun _=>unitExp) (fun _=>unitExp))

def rdgap {d:ℕ} (k:ℕ) (v:ArrayPair d):ℝ:=(cappedMass k v.2:ℝ)-cappedMass k v.1

theorem same_seed_identity {M a:ℝ} {d:ℕ} (k:ℕ) (z:Fin d→ℝ×ℝ) :
    (rdgap k (decoded (a*M) z)-a*rdgap k (decoded M z))/(k:ℝ) =
      ∑i,letter a (((i.val:ℝ)+1)/M) (hwgt k i) (z i) := by
  simp only [rdgap,decoded,cappedMass,Nat.cast_sum,Nat.cast_mul]
  simp only [letter,res,hwgt]
  simp_rw [div_div, mul_comm M a]
  rw [mul_sub,Finset.mul_sum,Finset.mul_sum]
  simp only [←Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem simultaneous {d:ℕ} {a M b:ℝ} (p:0<M) (pa:0<a) (a2:a≤2)
    (hb:∀i:Fin d,((i.val:ℝ)+1)/M≤b) (hab:∀i:Fin d,((i.val:ℝ)+1)/M/a≤b)
    {t:ℝ} (pt:0≤t) (bound:t≤1/4) (u:ℝ) :
    (pairedRow d).real {z | ∃k:Fin (d+1), u ≤ |(rdgap k.val (decoded (a*M) z)-a*rdgap k.val (decoded M z))/(k.val:ℝ)|}
    ≤ 2*(d+1)*exp (-t*u+t^2*∑i:Fin d,4*rvar a (((i.val:ℝ)+1)/M) b) := by
  let h(i:Fin d):ℝ:=((i.val:ℝ)+1)/M
  let g(k:Fin (d+1)) (z:Fin d→ℝ×ℝ):=∑i,letter a (h i) (hwgt k.val i) (z i)
  let A(k:Fin (d+1)):= {z | u≤|g k z|}
  let cost := exp (-t*u+t^2*∑i:Fin d,4*rvar a (h i) b)
  have H (k:Fin (d+1)) : (pairedRow d).real (A k) ≤ 2*cost := by
    have pos:=actual_upper a b h (hwgt k.val) pa a2 (fun i=>by dsimp [h];positivity) hb hab (hwgt_small k.val) pt bound u
    have neg:=actual_upper a b h (fun i=> -(hwgt k.val i)) pa a2 (fun i=>by dsimp [h];positivity) hb hab
      (fun i => (abs_neg _).le.trans (hwgt_small k.val i)) pt bound u
    have U : A k = {z | u≤g k z}∪{z | u≤∑i,letter a (h i) (-hwgt k.val i) (z i)} := by
      ext z
      simp only [A,Set.mem_ofPred_eq,le_abs,Set.mem_union,g,letter,neg_mul,Finset.sum_neg_distrib]
    rw [U]
    exact (measureReal_union_le _ _).trans ((add_le_add pos neg).trans_eq (by ring))
  have U : {z | ∃k:Fin (d+1), u ≤ |(rdgap k.val (decoded (a*M) z)-a*rdgap k.val (decoded M z))/(k.val:ℝ)|} = ⋃k,A k := by
    ext z;simp only [Set.mem_ofPred_eq,mem_iUnion,A,g,same_seed_identity,h]
  rw [U]
  apply (measureReal_iUnion_fintype_le A).trans
  apply (sum_le_sum (fun k _=>H k)).trans_eq
  simp [cost,h];ring

#print axioms row_actual
#print axioms same_seed_identity
#print axioms simultaneous
end KiwiLean.R007.BlockFourier.Temperature
