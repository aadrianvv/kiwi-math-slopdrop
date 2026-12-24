import KiwiLean.R033.CopyChoiceLaw
import KiwiLean.R033.PartialCube
import KiwiLean.R033.GoodSiteCount
import Mathlib.Topology.Maps.Proper.Basic
/-! Genuine continuum near-contact event for an arbitrary finite polynomial,
with an arbitrary fixed continuous background. On every exposure with at
least 2m good even sites, the full adaptive mask has small conditional mass.
The underlying two independent samples at each site still have their exact
original distribution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
def evenPoly (N:ℕ) (B:ℝ→ℝ) (v:Fin N→ℝ) (x:ℝ):ℝ:=B x+∑i:Fin N,v i*x^(2*i.val)
def nearCoefficients (N:ℕ) (B:ℝ→ℝ) (I:Set ℝ) (δ:ℝ):Set (Fin N→ℝ):=
  {v | (∀x∈I,-δ≤evenPoly N B v x) ∧ ∃x∈I,evenPoly N B v x≤δ}
theorem near_coefficients_closed (N:ℕ) (B:ℝ→ℝ) (hB:Continuous B) (I:Set ℝ) (hI:IsCompact I) (δ:ℝ):
    IsClosed (nearCoefficients N B I δ):=by
  let : CompactSpace I:=isCompact_iff_compactSpace.mp hI
  have Cts:Continuous (fun z:(Fin N→ℝ)×I=>evenPoly N B z.1 z.2):=by unfold evenPoly;fun_prop
  have L:IsClosed (⋂x:I,{v:Fin N→ℝ|-δ≤evenPoly N B v x}):=by
    apply isClosed_iInter;intro x
    exact isClosed_le continuous_const (Cts.comp (continuous_id.prodMk continuous_const))
  have U:=isClosedMap_fst_of_compactSpace _ (isClosed_le Cts continuous_const (g:=fun _=>δ))
  have E:nearCoefficients N B I δ=(⋂x:I,{v:Fin N→ℝ|-δ≤evenPoly N B v x})∩
      (Prod.fst '' {z:(Fin N→ℝ)×I|evenPoly N B z.1 z.2≤δ}):=by
    ext v
    simp [nearCoefficients]
  rw [E];exact L.inter U
def markedPairs (a:ℝ):Set (ℝ×ℝ):={v|a≤v.2-v.1}
theorem markedPairs_meas (a:ℝ):MeasurableSet (markedPairs a):=(isClosed_le continuous_const (continuous_snd.sub continuous_fst)).measurableSet

theorem adaptive_mask_small_end (N m:ℕ) (B:ℝ→ℝ) (I:Set ℝ) (v:Fin N→ℝ×ℝ) {a d δ:ℝ}
    (ha:0≤a) (hd:0≤d) (d1:d≤1) (sep:∀x∈I,d≤|x|) (ep:0≤δ) (gap:2*δ<a*d^(2*N))
    (many:2*m≤(goodSites N (markedPairs a) v).card):
    (uniformOn (Set.univ:Set (Finset (Fin N)))).real
      {s|chooseCopy s v∈nearCoefficients N B I δ}≤1/√((m:ℝ)+1):=by
  classical
  obtain ⟨sel,sub,hcard⟩:=Finset.exists_subset_card_eq many
  let α:=↥sel
  let β:=↥((sel:Set (Fin N))ᶜ)
  let f:Fin (2*m)≃α:=(Fintype.equivFinOfCardEq (by simpa only [α,Fintype.card_coe] using hcard)).symm
  let e:(Fin (2*m)⊕β)≃Fin N:=(Equiv.sumCongr f (Equiv.refl β)).trans (Equiv.Set.sumCompl (sel:Set (Fin N)))
  let bs:=evenPoly N B (fun i=>(v i).1)
  let inc:=fun (i:Fin N) (x:ℝ)=>((v i).2-(v i).1)*x^(2*i.val)
  have BV(s:Finset (Fin N)) (x:ℝ):evenPoly N B (chooseCopy s v) x=bitValue bs inc s x:=by
    have H(i:Fin N):chooseCopy s v i*x^(2*i.val)=(v i).1*x^(2*i.val)+(if i∈s then inc i x else 0):=by
      by_cases hi:i∈s <;> simp [chooseCopy,hi,inc];ring
    simp only [evenPoly,bitValue,bs,H,Finset.sum_add_distrib]
    rw [←Finset.sum_filter];simp;ring
  have E:{s|chooseCopy s v∈nearCoefficients N B I δ}=(nearMin bs inc I δ:Set (Finset (Fin N))):=by
    ext s
    simp only [Set.mem_ofPred,nearCoefficients,Finset.mem_coe,nearMin,Finset.mem_filter,Finset.mem_univ,true_and,BV]
  rw [E]
  simp only [measureReal_def,uniformOn_univ,Measure.count_apply_finset,ENNReal.toReal_div,ENNReal.toReal_natCast,
    Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  have T:=partial_cube_sqrt m e bs inc I ep
  simp only [Fintype.card_fin] at T
  apply T
  intro i x hx
  let j:=e (.inl i)
  have J:j∈sel:=(f i).property
  have hge:a≤(v j).2-(v j).1:=(Finset.mem_filter.mp (sub J)).2
  have deg:2*j.val≤2*N:=by omega
  have val:d^(2*N)≤|x|^(2*j.val):=(pow_le_pow_of_le_one hd d1 deg).trans (pow_le_pow_left₀ hd (sep x hx) _)
  have nn:0≤x^(2*j.val):=by rw [pow_mul];exact pow_nonneg (sq_nonneg _) _
  rw [pow_abs,abs_of_nonneg nn] at val
  exact gap.trans_le (mul_le_mul hge val (pow_nonneg hd _) (ha.trans hge))
#print axioms near_coefficients_closed
#print axioms adaptive_mask_small_end
end KiwiLean.R033
