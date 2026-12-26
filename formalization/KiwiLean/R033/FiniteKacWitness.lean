import KiwiLean.R033.AdaptiveSmallEnd
/-! The exact compact continuum near-contact event for the finite Kac polynomial. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
def finiteKac (n:ℕ)(v:Fin n→ℝ)(x:ℝ):ℝ:=∑i:Fin n,v i*x^i.val
def kacNear (n:ℕ)(I:Set ℝ)(δ:ℝ):Set (Fin n→ℝ):={v|(∀x∈I,-δ≤finiteKac n v x)∧∃x∈I,finiteKac n v x≤δ}
theorem kacNear_closed (n:ℕ)(I:Set ℝ)(hI:IsCompact I)(δ:ℝ):IsClosed (kacNear n I δ):=by
  let :CompactSpace I:=isCompact_iff_compactSpace.mp hI
  have P:Continuous (fun z:(Fin n→ℝ)×I=>finiteKac n z.1 z.2):=by unfold finiteKac;fun_prop
  have L:IsClosed (⋂x:I,{v:Fin n→ℝ|-δ≤finiteKac n v x}):=by
    apply isClosed_iInter;intro x
    exact isClosed_le continuous_const (P.comp (continuous_id.prodMk continuous_const))
  have U:=isClosedMap_fst_of_compactSpace _ (isClosed_le P continuous_const (g:=fun _=>δ))
  have E:kacNear n I δ=(⋂x:I,{v:Fin n→ℝ|-δ≤finiteKac n v x})∩(Prod.fst '' {z:(Fin n→ℝ)×I|finiteKac n z.1 z.2≤δ}):=by
    ext z;simp [kacNear]
  rw [E];exact L.inter U


#print axioms kacNear_closed
end KiwiLean.R033
