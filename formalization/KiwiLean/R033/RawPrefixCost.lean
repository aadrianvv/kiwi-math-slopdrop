import KiwiLean.R033.RawPrefixObservables
import KiwiLean.R033.PrefixCauchy
/-! Any uniform per-block cost has only polynomial growth in the
number of *coefficients* in a raw prefix, uniformly in the sampling horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem raw_prefix_cost {C:ℝ}(cp:0<C):∃k:ℕ,∀m H:ℕ,0<m→
    C^(Fintype.card {i:Fin (prefixCover H)//¬prefixCover m ≤ i.val})≤3^k*(m:ℝ)^k:=by
  obtain ⟨k,h⟩:=Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually (eventually_ge_atTop (max 1 C)))
  refine ⟨k,?_⟩
  intro m H hm
  let I:Type:={i:Fin (prefixCover H)//¬prefixCover m ≤ i.val}
  let toFin:=fun (i:I)=>(⟨i.val.val,lt_of_not_ge i.property⟩:Fin (prefixCover m))
  have inj:Function.Injective toFin:=by
    intro i j eq
    have same : i.val.val = j.val.val := congrArg (fun x : Fin (prefixCover m) => x.val) eq
    exact Subtype.ext (Fin.ext same)
  have count:Fintype.card I≤prefixCover m:=by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective toFin inj
  have one:1≤max 1 C:=le_max_left _ _
  have ck:max 1 C≤(2:ℝ)^k:=h k le_rfl
  calc C^(Fintype.card I)≤(max 1 C)^(Fintype.card I):=pow_le_pow_left₀ cp.le (le_max_right _ _) _
       _ ≤ (max 1 C)^(prefixCover m):=pow_le_pow_right₀ one count
       _ ≤ ((2:ℝ)^k)^(prefixCover m):=pow_le_pow_left₀ (zero_le_one.trans one) ck _
       _ = ((2:ℝ)^(prefixCover m))^k:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
       _ ≤ ((m:ℝ)+2)^k:=pow_le_pow_left₀ (by positivity) (prefixCover_size m) _
       _ ≤ (3*(m:ℝ))^k:=by
               apply pow_le_pow_left₀ (by positivity)
               have u:1≤(m:ℝ):=by exact_mod_cast (show 1≤m by omega)
               linarith
       _ = _ :=mul_pow .. 
#print axioms raw_prefix_cost
end KiwiLean.R033
