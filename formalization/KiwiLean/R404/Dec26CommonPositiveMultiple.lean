import KiwiLean.R404.Dec26EligiblePositiveFormula
/-! Honest common-denominator assembly for many different observations.
Each negative query may choose its own coarse grid and tolerance.
Refine by the product once, then price the union of ALL eligible
positive reads on the same board. Independence is nowhere used. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter
open scoped Classical Topology BigOperators
noncomputable section

theorem finite_common_multiple {I:Type*}[Fintype I](k:I→ℕ)(pos:∀i,0<k i):
    ∃K:ℕ,0<K ∧ ∃s:I→ℕ,(∀i,0<s i) ∧ ∀i,k i*s i=K:=by
  classical
  let K:=∏i,k i
  have kp:0<K:=Finset.prod_pos (fun i _=>pos i)
  have dv (i):k i∣K:=Finset.dvd_prod_of_mem k (Finset.mem_univ i)
  refine ⟨K,kp,fun i=>K/(k i),fun i=>?_,fun i=>Nat.mul_div_cancel' (dv i)⟩
  have eq:=Nat.mul_div_cancel' (dv i)
  apply Nat.pos_of_ne_zero
  intro zero
  change K/(k i)=0 at zero
  rw [zero,Nat.mul_zero] at eq
  exact kp.ne' eq.symm

theorem panel_mismatch_price {Ω I:Type*}[MeasurableSpace Ω][Fintype I](μ:Measure Ω)[IsFiniteMeasure μ]
    (F G:I→Set Ω){δ:ℝ}(cost:∀i,μ.real {ω|¬(ω∈F i↔ω∈G i)}≤δ):
    |μ.real {ω|∀i,ω∈F i}-μ.real {ω|∀i,ω∈G i}|≤(Fintype.card I:ℝ)*δ:=by
  let O:=⋃i:I,{ω|¬(ω∈F i↔ω∈G i)}
  have out {ω:Ω}(off:ω∉O)(i:I):ω∈F i↔ω∈G i:=by by_contra no;exact off (mem_iUnion.mpr ⟨i,no⟩)
  have a:{ω|∀i,ω∈F i}⊆{ω|∀i,ω∈G i}∪O:=by
    intro ω allF
    by_cases h:ω∈O
    · exact Or.inr h
    exact Or.inl (fun i=>(out h i).mp (allF i))
  have b:{ω|∀i,ω∈G i}⊆{ω|∀i,ω∈F i}∪O:=by
    intro ω allG
    by_cases h:ω∈O
    · exact Or.inr h
    exact Or.inl (fun i=>(out h i).mpr (allG i))
  have spent:μ.real O≤(Fintype.card I:ℝ)*δ:=by
    refine (measureReal_iUnion_fintype_le ..).trans ?_
    calc _≤∑_i:I,δ:=Finset.sum_le_sum (fun i _=>cost i)
         _=_:=by simp
  have v:=(measureReal_mono (μ:=μ) a).trans (measureReal_union_le ..)
  have w:=(measureReal_mono (μ:=μ) b).trans (measureReal_union_le ..)
  rw [abs_le]
  constructor <;> linarith

theorem genuine_joint_on_multiples {Ω I:Type*}[MeasurableSpace Ω][Fintype I]{J:I→Type*}[∀i,Fintype (J i)]
    (μ:Measure Ω)[IsFiniteMeasure μ](orig:I→ℕ→Set Ω)(k:I→ℕ)(pos:∀i,0<k i)
    (E:∀i,ℕ→J i→Set Ω)(me:∀i n j,MeasurableSet (E i n j))
    (eligible:∀i,J i→Prop)(accept:∀i,(J i→Prop)→Prop)
    (erase:∀i T,accept i T↔accept i (fun j=>eligible i j ∧ T j))
    (joint:∀s:I→ℕ,(∀i,0<s i)→∀G:Finset (Sigma J),(∀p∈G,eligible p.1 p.2)→
      ∃z:ℝ,Tendsto (fun n=>μ.real (cylinder (fun p:Sigma J=>E p.1 (s p.1*n) p.2) G ∅)) atTop (𝓝 z))
    {δ:ℝ}(cost:∀i,∀ᶠ n:ℕ in atTop,μ.real {ω|¬(ω∈orig i (k i*n)↔accept i (fun j=>ω∈E i n j))}≤δ):
    ∃K:ℕ,0<K ∧ ∃g:ℕ→ℝ,∃z:ℝ,Tendsto g atTop (𝓝 z) ∧
       ∀ᶠ n:ℕ in atTop,|μ.real {ω|∀i,ω∈orig i (K*n)}-g n|≤(Fintype.card I:ℝ)*δ:=by
  obtain ⟨K,kp,s,sp,mag⟩:=finite_common_multiple k pos
  let W:=fun n (p:Sigma J)=>E p.1 (s p.1*n) p.2
  let mask:=fun p:Sigma J=>eligible p.1 p.2
  let vote:=fun T:Sigma J→Prop=>∀i,accept i (fun j=>T ⟨i,j⟩)
  have same (T:Sigma J→Prop):vote T↔vote (fun p=>mask p ∧ T p):=
    forall_congr' fun i=>erase i _
  obtain ⟨z,limit⟩:=finite_formula_from_eligible (fun _=>μ) W (fun n p=>me p.1 _ p.2)
    mask (joint s sp) vote same
  refine ⟨K,kp,_,z,limit,?_⟩
  have fine (i):Tendsto (fun n:ℕ=>s i*n) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro H
    filter_upwards [eventually_ge_atTop H] with n hn
    exact hn.trans (Nat.le_mul_of_pos_left n (sp i))
  filter_upwards [eventually_all.mpr (fun i=>(fine i).eventually (cost i))] with n ok
  apply panel_mismatch_price
  intro i
  have old:=ok i
  rwa [←Nat.mul_assoc,mag i] at old

#print axioms genuine_joint_on_multiples
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
