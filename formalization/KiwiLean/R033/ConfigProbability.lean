import KiwiLean.R033.LevelBudget
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
/-! Global rare-event transfer, including unbounded marks and any
finite number of dyadic blocks. We sum level configurations with the
*actual* polynomial event, not with a fictitious independent marks law.
The estimate is uniform as the level truncation tends to infinity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real Finset
open scoped ENNReal
def uncap {M:ℕ}{ι:Type*}(v:ι→Option (Fin M)):ι→Option ℕ:=fun i=>(v i).map Fin.val
def hasLarge {ι:Type*}(K:ℕ)(v:ι→Option ℕ):Prop:=∃i k,v i=some k ∧ K≤k
def boundedLevel {ι:Type*}(M:ℕ)(v:ι→Option ℕ):Prop:=∀i k,v i=some k→k<M

theorem finite_level_rep {ι:Type*}{M:ℕ}(v:ι→Option ℕ)(B:boundedLevel M v):
    ∃u:ι→Option (Fin M),uncap u=v:=by
  let f(i:ι):Option (Fin M):=match h:v i with
    | none=>none
    | some k=>some ⟨k,B i k h⟩
  refine ⟨f,funext fun i=>?_⟩
  dsimp only [uncap,f]
  split <;>simp_all

theorem uncapped_large {ι:Type*}{M K:ℕ}(v:ι→Option (Fin M)):
    hasLarge K (uncap v) ↔ ∃i k,v i=some k ∧ K≤k.val:=by
  constructor
  · rintro ⟨i,k,e,b⟩
    cases h:v i with
    | none=>simp [uncap,h] at e
    | some j=>simp only [uncap,h,Option.map_some,Option.some.injEq] at e
              exact ⟨i,j,h,e.symm ▸ b⟩
  · rintro ⟨i,k,e,b⟩
    exact ⟨i,k.val,by simp [uncap,e],b⟩

theorem finite_level_bound {ι:Type*}[Fintype ι](v:ι→Option ℕ):∃M,boundedLevel M v:=by
  classical
  let h:=fun i=>(v i).getD 0
  refine ⟨(∑i,h i)+1,?_⟩
  intro i k e
  have b:h i≤∑j,h j:=Finset.single_le_sum (f:=h) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have he:h i=k:=by simp [h,e]
  omega

theorem original_large_configs {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ:Measure Ω)[IsFiniteMeasure μ](B:Set Ω)(W:Ω→ι→Option ℕ)
    (a:ι→ℝ)(a0:∀i,0≤a i){s Z:ℝ}(s0:0≤s)(s1:s<1)(z:0<Z)(K:ℕ)
    (price:∀M,∀v:ι→Option (Fin M),hasLarge K (uncap v)→
       μ.real {ω|ω∈B ∧ W ω=uncap v}≤Z*∏i,levelWeight (a i) (s^2) (v i)):
    μ.real {ω|ω∈B ∧ hasLarge K (W ω)}/Z≤s^K*exp (∑i,a i/(1-s)):=by
  classical
  let A:=fun M:ℕ=>{ω|ω∈B ∧ hasLarge K (W ω) ∧ boundedLevel M (W ω)}
  let H:=s^K*exp (∑i,a i/(1-s))
  have pH:0≤H:=mul_nonneg (pow_nonneg s0 _) (exp_pos _).le
  have fin(M:ℕ):μ.real (A M)≤Z*H:=by
    let E:=fun v:ι→Option (Fin M)=>if hasLarge K (uncap v) then {ω|ω∈B ∧ W ω=uncap v} else ∅
    have incl:A M⊆⋃v,E v:=by
      rintro ω ⟨b,h,t⟩
      obtain ⟨v,e⟩:=finite_level_rep (W ω) t
      exact mem_iUnion.mpr ⟨v,by simp only [E,e,ite_eq_left h,mem_ofPred_eq];exact ⟨b,True.intro⟩⟩
    have term(v:ι→Option (Fin M)):μ.real (E v)≤Z*(
        if ∃i k,v i=some k ∧ K≤k.val then ∏i,levelWeight (a i) (s^2) (v i) else 0):=by
      by_cases h:hasLarge K (uncap v)
      · simpa only [E,ite_eq_left h,ite_eq_left ((uncapped_large v).mp h)] using price M v h
      · simp only [E,ite_eq_right h,ite_eq_right (fun e=>h ((uncapped_large v).mpr e)),measureReal_empty,mul_zero,le_refl]
    refine (measureReal_mono incl).trans ((measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum (fun v _=>term v)).trans ?_))
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (level_configuration_bound a a0 s0 s1 M K) z.le
  have mono:Monotone A:=by intro i j ij ω ⟨b,h,c⟩;exact ⟨b,h,fun l k e=>(c l k e).trans_le ij⟩
  have union:(⋃M,A M)={ω|ω∈B ∧ hasLarge K (W ω)}:=by
    ext ω
    constructor
    · intro h;obtain ⟨M,b,h,_⟩:=mem_iUnion.mp h;exact ⟨b,h⟩
    · rintro ⟨b,h⟩;obtain ⟨M,t⟩:=finite_level_bound (W ω);exact mem_iUnion.mpr ⟨M,b,h,t⟩
  have en(M:ℕ): μ (A M) ≤ENNReal.ofReal (Z*H):=by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ (A M))]
    exact ENNReal.ofReal_le_ofReal (fin M)
  apply (div_le_iff₀ z).mpr
  rw [←union,mul_comm H]
  have e:μ (⋃M,A M) ≤ENNReal.ofReal (Z*H):=by rw [mono.measure_iUnion];exact iSup_le en
  simpa only [Measure.real,ENNReal.toReal_ofReal (mul_nonneg z.le pH)] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top e)
#print axioms original_large_configs
end KiwiLean.R033
