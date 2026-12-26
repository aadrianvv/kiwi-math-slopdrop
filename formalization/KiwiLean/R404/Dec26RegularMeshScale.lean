import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

/-! Scale-selection alternative for the CCK boundary convention. A countable
family of rational monotone prices has simultaneous arbitrarily close
rational lower/upper brackets at a common real dilation, without an
assumption that a predetermined dilation is regular. An exact rounded
dilation by 0<s≤1 sees EVERY positive integer mesh, not a subsequence
with unknown limiting sampling density. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set
open scoped Topology

private def lowerRange (f:ℚ→ℝ)(s:ℝ):Set ℝ:={y|∃r:ℚ,(r:ℝ)≤s ∧ y=f r}
private theorem lower_nonempty (f:ℚ→ℝ)(s:ℝ):(lowerRange f s).Nonempty:=by
  obtain ⟨r,_,rs⟩:=exists_rat_btwn (sub_one_lt s)
  exact ⟨f r,r,rs.le,rfl⟩
private theorem lower_bounded {f:ℚ→ℝ}(b:∀q,f q≤1)(s:ℝ):BddAbove (lowerRange f s):=by
  refine ⟨1,?_⟩;rintro _ ⟨r,_,rfl⟩;exact b r
private def extension (f:ℚ→ℝ)(s:ℝ):ℝ:=sSup (lowerRange f s)
private theorem ext_mono {f:ℚ→ℝ}(b:∀q,f q≤1):Monotone (extension f):=by
  intro s t st
  apply csSup_le_csSup (lower_bounded b t) (lower_nonempty f s)
  rintro _ ⟨r,rs,rfl⟩;exact ⟨r,rs.trans st,rfl⟩
private theorem ext_rat {f:ℚ→ℝ}(m:Monotone f)(b:∀q,f q≤1)(q:ℚ):extension f (q:ℝ)=f q:=by
  apply le_antisymm
  · apply csSup_le (lower_nonempty f q)
    rintro _ ⟨r,rq,rfl⟩;exact m (by exact_mod_cast rq)
  exact le_csSup (lower_bounded b _) ⟨q,le_rfl,rfl⟩

theorem simultaneous_regular_scales {I:Type*}[Countable I]
    (p:I→ℚ→ℝ)(mon:∀i,Monotone (p i))(bd:∀i q,p i q≤1){lo hi:ℝ}(width:lo<hi):
    ∃s∈Ioo lo hi,∀i,∀ε:ℝ,0<ε→∀ρ:ℝ,0<ρ→∃a b:ℚ,
      s-ρ<a ∧ (a:ℝ)<s ∧ s<b ∧ (b:ℝ)<s+ρ ∧ p i b-p i a<ε:=by
  let bad:Set ℝ:=⋃i,{s|¬ContinuousAt (extension (p i)) s}
  have count:bad.Countable:=countable_iUnion (fun i=>(ext_mono (bd i)).countable_not_continuousAt)
  obtain ⟨s,notbad,range⟩:=(count.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr width)
  refine ⟨s,range,?_⟩
  intro i ε ep ρ rp
  have good:ContinuousAt (extension (p i)) s:=by
    by_contra ng;exact notbad (mem_iUnion.mpr ⟨i,ng⟩)
  obtain ⟨δ,dp,around⟩:=Metric.continuousAt_iff.mp good (ε/3) (by positivity)
  let k:=min ρ δ
  have kp:0<k:=lt_min rp dp
  obtain ⟨a,la,as'⟩:=exists_rat_btwn (show s-k<s by linarith)
  obtain ⟨b,sb,ub⟩:=exists_rat_btwn (show s<s+k by linarith)
  change s-min ρ δ < _ at la
  change (b:ℝ) < s+min ρ δ at ub
  have limA:=around (x:=(a:ℝ)) (by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr as')];linarith only [la,min_le_right ρ δ])
  have limB:=around (x:=(b:ℝ)) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr sb)];linarith only [ub,min_le_right ρ δ])
  rw [ext_rat (mon i) (bd i),Real.dist_eq] at limA
  rw [ext_rat (mon i) (bd i),Real.dist_eq] at limB
  refine ⟨a,b,by linarith only [la,min_le_left ρ δ],as',sb,by linarith only [ub,min_le_left ρ δ],?_⟩
  linarith only [le_abs_self (p i b-extension (p i) s),neg_le_abs (p i a-extension (p i) s),limA,limB,ep]

theorem floor_dilation_hits {s:ℝ}(sp:0<s)(one:s≤1)(k:ℕ):
    ⌊s*(⌈(k:ℝ)/s⌉₊:ℝ)⌋₊=k:=by
  have kn:0≤(k:ℝ)/s:=by positivity
  have l:=Nat.le_ceil ((k:ℝ)/s)
  have u:=Nat.ceil_lt_add_one kn
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · have :=(div_le_iff₀ sp).mp l;linarith only [this,mul_comm (⌈(k:ℝ)/s⌉₊:ℝ) s]
  · have v:=mul_lt_mul_of_pos_right u sp
    rw [add_mul,div_mul_cancel₀ _ sp.ne',one_mul] at v
    linarith only [v,one,mul_comm (⌈(k:ℝ)/s⌉₊:ℝ) s]

theorem from_one_dilation {X:Type*}[TopologicalSpace X](f:ℕ→X){s:ℝ}(sp:0<s)(one:s≤1){L:X}
    (conv:Tendsto (fun n:ℕ=>f ⌊s*(n:ℝ)⌋₊) atTop (𝓝 L)):
    Tendsto f atTop (𝓝 L):=by
  have cofinal:Tendsto (fun k:ℕ=>⌈(k:ℝ)/s⌉₊) atTop atTop:=by
    apply tendsto_atTop_atTop.mpr;intro b;refine ⟨b,?_⟩;intro k bk
    have kn:0≤(k:ℝ):=by positivity
    have le:(k:ℝ)≤(k:ℝ)/s:=(le_div_iff₀ sp).mpr (mul_le_of_le_one_right kn one)
    exact bk.trans (by exact_mod_cast le.trans (Nat.le_ceil ((k:ℝ)/s)))
  simpa only [Function.comp_def,floor_dilation_hits sp one] using conv.comp cofinal

#print axioms simultaneous_regular_scales
#print axioms from_one_dilation
end KiwiLean.R404.GPSRoom
end
