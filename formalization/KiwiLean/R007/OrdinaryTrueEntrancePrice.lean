import KiwiLean.R007.RoundedEntrancePrice
import KiwiLean.R007.ExactTemperatureCuts
/-! Exact entrance weight for arbitrary finite cuts of the actual integer
Durfee contrast. All remaining coordinates and the wall may be dependent.
Freshness is required only for the one positive unit-rank letter. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.FreshSeed
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.BlockFourier
open KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal

theorem unit_rank_readout {d k:ℕ}(kp:0<k)(x:Fin (d+1)→ℕ)(v:Fin d→ℕ)(j:ℕ):
    rdgap k (x,Fin.cons j v)=rdgap k (x,Fin.cons 0 v)+(j:ℝ):=by
  have base:min k 1=1:=min_eq_right (by omega:1≤k)
  have plus:cappedMass k (Fin.cons j v)=cappedMass k (Fin.cons 0 v)+j:=by
    simp only [cappedMass,Fin.sum_univ_succ,Fin.val_zero,Fin.cons_zero,Fin.cons_succ,zero_add,
      base,one_mul]
    omega
  unfold rdgap
  simp only [Prod.snd,Prod.fst,plus,Nat.cast_add];ring

theorem literal_cut_entrance_price {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    {d:ℕ}(s:Finset ℕ)(ne:s.Nonempty)(pos:∀k∈s,0<k)
    (x:Ω→Fin (d+1)→ℕ)(y:Ω→Fin d→ℕ)(mx:Measurable x)(my:Measurable y)
    (g:ℕ→Ω→ℝ)(mg:∀k∈s,Measurable (g k)){h:ℝ}(hp:0<h):
    let R:=fun k ω=>g k ω-h*rdgap k (x ω,Fin.cons 0 (y ω))
    let B:=s.sup' ne R
    (μ.prod unitExp) {z:Ω×ℝ|∀k∈s,g k z.1≤h*rdgap k (x z.1,Fin.cons (rounded h z.2) (y z.1))}=
      ∫⁻ω,ENNReal.ofReal (exp (-latticeThreshold h (B ω))) ∂μ:=by
  intro R B
  have M(k:ℕ)(ks:k∈s):Measurable (R k):=by
    let V:=fun z:(Fin (d+1)→ℕ)×(Fin d→ℕ)=>rdgap k (z.1,Fin.cons 0 z.2)
    exact (mg k ks).sub (((measurable_of_countable V).comp (mx.prodMk my)).const_mul h)
  have mb:Measurable B:=Finset.measurable_sup' ne M
  refine Eq.trans (congrArg (μ.prod unitExp) ?_) (rounded_seed_environment μ mb hp)
  ext z
  change (∀k∈s,g k z.1≤h*rdgap k (x z.1,Fin.cons (rounded h z.2) (y z.1)))↔B z.1≤_
  rw [show B z.1=s.sup' ne (fun k=>R k z.1) from Finset.sup'_apply ..,Finset.sup'_le_iff]
  constructor <;> intro H k ks <;> have W:=H k ks
  · rw [unit_rank_readout (pos k ks),mul_add] at W
    change g k z.1-h*rdgap k (x z.1,Fin.cons 0 (y z.1))≤_
    linarith only [W]
  · change g k z.1-h*rdgap k (x z.1,Fin.cons 0 (y z.1))≤_ at W
    rw [unit_rank_readout (pos k ks),mul_add]
    linarith only [W]

theorem entrance_weight_lipschitz (x y:ℝ):
    |exp (-max x 0)-exp (-max y 0)|≤|x-y|:=by
  wlog xy:x≤y generalizing x y
  · simpa only [abs_sub_comm (exp _) (exp _),abs_sub_comm x y] using this y x (le_of_not_ge xy)
  let a:=max x 0;let b:=max y 0
  have a0:0≤a:=le_max_right _ _
  have ab:a≤b:=max_le_max_right _ xy
  have e0:0≤1-exp (a-b):=sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr ab))
  have small:1-exp (a-b)≤b-a:=by linarith only [add_one_le_exp (a-b)]
  have l:exp (-a)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr a0)
  have id:exp (-a)-exp (-b)=exp (-a)*(1-exp (a-b)):=by
    rw [mul_sub,mul_one,←exp_add];congr 2;ring
  change |exp (-a)-exp (-b)|≤_
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg ab))),id]
  have jump:b-a≤y-x:=by
    exact (max_sub_max_le_max y 0 x 0).trans_eq (by simp only [sub_self,max_eq_left (sub_nonneg.mpr xy)])
  exact ((mul_le_mul_of_nonneg_right l e0).trans_eq (one_mul _)).trans (small.trans (jump.trans
    (by simpa only [abs_sub_comm y x] using (le_abs_self (y-x)))))

theorem rounded_entrance_changes {x y h:ℝ}(hp:0<h):
    |exp (-latticeThreshold h x)-exp (-max y 0)|≤h+|x-y|:=by
  have A:=rounded_seed_price_error hp x
  have tri:=abs_sub_le (exp (-latticeThreshold h x)) (exp (-max x 0)) (exp (-max y 0))
  rw [abs_sub_comm (exp (-latticeThreshold h x)) (exp (-max x 0)),abs_of_nonneg A.1] at tri
  exact tri.trans (add_le_add A.2 (entrance_weight_lipschitz x y))

#print axioms literal_cut_entrance_price
#print axioms rounded_entrance_changes
end KiwiLean.R007.FreshSeed
