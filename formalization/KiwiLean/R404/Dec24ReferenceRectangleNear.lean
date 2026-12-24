import KiwiLean.R404.Dec24ReferenceRectGeometry
import KiwiLean.R404.Dec24ReferenceLengthUpper
import KiwiLean.R404.Dec24ReferenceArmUniform
import KiwiLean.R404.Dec24ReferenceRectangleCore
/-! Fixed-aspect subcritical rectangle tails (Nolin 2008, Remark 38, eq. 7.23)
and the two-sided characteristic-length product, not a hypothesis on a cluster
shell. The same minority crossing handles the supercritical closed color;
all constants precede the bias, sides, and desired integer radius. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Filter Clock
open scoped Topology
def PublishedMinorityRectangle (ε B b:ℝ):Prop :=
  ∀ p:Bias,(p:ℝ)<1/2 → ∀ n:ℕ,2≤n →
    (siteLaw p).real (relaxedHorizontal 0 0 n (20*n))≤B*Real.exp (-(b*((n:ℝ)/(nolinLength ε p:ℝ))))

private theorem minority_lower {p:Bias}(off:(p:ℝ)≠1/2):(minority p:ℝ)<1/2:=by
  unfold minority
  split_ifs with hp
  · exact hp
  · change 1-(p:ℝ)<1/2
    have h:=lt_of_le_of_ne (le_of_not_gt hp) (Ne.symm off)
    linarith
private theorem minority_idem {p:Bias}(off:(p:ℝ)≠1/2):minority (minority p)=minority p:=
  ite_eq_left (minority_lower off)
private theorem same_length {p:Bias}(off:(p:ℝ)≠1/2)(ε:ℝ):
    nolinLength ε (minority p)=nolinLength ε p := by
  unfold nolinLength;rw [minority_idem off]

theorem near_reference_rectangle_inputs {ε q g η ρ G B b c d:ℝ}{free:Bool}
    (P:PublishedStrips ε q g η)(upper:PublishedUpperProduct ε ρ G free)(gpos:0<G)
    (decay:PublishedMinorityRectangle ε B b)(B0:0<B)(b0:0<b)(ρ0:0<ρ)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(cp:0<c)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ∃ θ A B₀ c₀:ℝ,0<θ ∧ θ<1/2 ∧ 0<A ∧ 0<B₀ ∧ 0<c₀ ∧
      ∀ p:Bias,(p:ℝ)≠1/2→|(p:ℝ)-1/2|≤θ →
      ((p:ℝ)<1/2 →SubcriticalTailInputs p (referenceRadius p) A B₀ c₀) ∧
      (1/2<(p:ℝ) →SupercriticalTailInputs p (referenceRadius p) A B₀ c₀) := by
  obtain ⟨A,Ap,arm⟩:=all_bias_inner_arm P amp oneWord dp sharp4 sharp1
  obtain ⟨C,Cp,lengthBd⟩:=reference_length_upper cp gpos sharp4 upper
  let θ:=min (1/4:ℝ) (min (η/2) ρ)
  have th:0<θ:=lt_min (by norm_num) (lt_min (half_pos P.near) ρ0)
  refine ⟨θ,A,B,b/C,th,(min_le_left _ _).trans_lt (by norm_num),Ap,B0,div_pos b0 Cp,?_⟩
  intro p off near
  have η2:θ≤η/2:=(min_le_right _ _).trans (min_le_left _ _)
  have length:(nolinLength ε p:ℝ)≤C*referenceRadius p:=
    lengthBd p off (near.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have np:0 < (nolinLength ε p:ℝ):=by
    have H:=P.product p off (near.trans_lt (η2.trans_lt (half_lt_self P.near)))
    by_contra! h
    have hz: (nolinLength ε p:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
    rw [hz] at H; linarith only [H,P.positive_g]
  have rp:0<referenceRadius p:=zero_lt_one.trans_le (referenceRadius_ge_one p off)
  have each (s:ℕ): (siteLaw (minority p)).real (relaxedHorizontal 0 0 (s+2) (20*(s+2)))≤
      B*Real.exp (-(b/C*((s:ℝ)/referenceRadius p))) := by
    have hd:=decay (minority p) (minority_lower off) (s+2) (by omega)
    rw [same_length off] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) B0.le)
    have h1: (s:ℝ)/(C*referenceRadius p)≤(s:ℝ)/(nolinLength ε p:ℝ):=div_le_div_of_nonneg_left (Nat.cast_nonneg _) np length
    have h2: (s:ℝ)/(nolinLength ε p:ℝ)≤((s+2:ℕ):ℝ)/(nolinLength ε p:ℝ):=
      div_le_div_of_nonneg_right (by push_cast;linarith) np.le
    calc b/C*((s:ℝ)/referenceRadius p)=b*((s:ℝ)/(C*referenceRadius p)):= by ring
         _≤_:= mul_le_mul_of_nonneg_left (h1.trans h2) b0.le
  constructor
  · intro sub; refine ⟨arm p off,fun s _=>?_⟩
    exact (paired_padded_bounds p s).1.trans (by simpa only [minority,ite_eq_left sub] using each s)
  · intro sup; refine ⟨arm p off,fun s _=>?_⟩
    exact (paired_padded_bounds p s).2.trans (by simpa only [minority,ite_eq_right (not_lt.mpr sup.le)] using each s)
#print axioms near_reference_rectangle_inputs
end KiwiLean.R404.Triangular.OrdinaryArms
