import KiwiLean.R033.LacunaryGap
/-! Detect one (and only one) exceptional mask on each fiber of the
unmarked coordinates. The first marked site that differs orders the
entire pair of polynomials in the same direction at every tested point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
def spacedPoly (N:ℕ) (B u:ℝ→ℝ) (v:Fin N→ℝ) (x:ℝ):ℝ:=B x+∑i:Fin N,v i*(u x)^i.val
def spacedNear (N:ℕ) (B u:ℝ→ℝ) (I:Set ℝ) (δ:ℝ):Set (Fin N→ℝ):=
  {v | (∀x∈I,-δ≤spacedPoly N B u v x) ∧ ∃ x∈I,spacedPoly N B u v x≤δ}
def boundedGood (a A:ℝ):Set (ℝ×ℝ):={v|a≤v.2-v.1 ∧ v.2-v.1≤A}
theorem boundedGood_meas (a A:ℝ):MeasurableSet (boundedGood a A):=
  (measurableSet_le measurable_const (measurable_snd.sub measurable_fst)).inter
    (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const)

theorem sparse_mask_injective {N:ℕ} (B u:ℝ→ℝ) (I:Set ℝ) (v:Fin N→ℝ×ℝ) {a A d r δ:ℝ}
    (ha:0<a) (A0:0≤A) (d0:0≤d) (dr:d≤r) (r1:r<1)
    (rng:∀x∈I,d≤u x ∧ u x≤r) (thin:2*A*r≤a*(1-r)) (gap:2*δ<(a/2)*d^N)
    (s t:Finset (Fin N)) (hs:chooseCopy s v∈spacedNear N B u I δ)
    (ht:chooseCopy t v∈spacedNear N B u I δ)
    (agree:∀i,v i∉boundedGood a A→(i∈s↔i∈t)):s=t:=by
  classical
  by_contra neq
  let D:Finset (Fin N):=univ.filter (fun i=>¬(i∈s↔i∈t))
  have ne:D.Nonempty:=by
    by_contra h
    apply neq;ext i;by_contra hh
    exact h ⟨i,by simp [D,hh]⟩
  let k:=D.min' ne
  have K:k∈D:=Finset.min'_mem D ne
  have fail:¬(k∈s↔k∈t):=(Finset.mem_filter.mp K).2
  have marked:v k∈boundedGood a A:=by by_contra m;exact fail (agree k m)
  have old(j:Fin N) (hj:j<k):(j∈s↔j∈t):=by
    by_contra bad
    exact (not_le_of_gt hj) (Finset.min'_le D j (by simp [D,bad]))
  have general (S T:Finset (Fin N)) (before:∀j<k,(j∈S↔j∈T))
      (bg:∀i,v i∉boundedGood a A→(i∈S↔i∈T)) (ks:k∉S) (kt:k∈T)
      (Snear:chooseCopy S v∈spacedNear N B u I δ) (Tnear:chooseCopy T v∈spacedNear N B u I δ):False:=by
    obtain ⟨x,hx,hT⟩:=Tnear.2
    have hS:=Snear.1 x hx
    have ux:0≤u x:=d0.trans (rng x hx).1
    have rx:u x<1:=(rng x hx).2.trans_lt r1
    have price:2*A*u x≤a*(1-u x):=(mul_le_mul_of_nonneg_left (rng x hx).2 (by positivity)).trans
      (thin.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (rng x hx).2 1) ha.le))
    have same(j:Fin N) (h:j<k):chooseCopy T v j=chooseCopy S v j:=by
      simp only [chooseCopy,(before j h).symm]
    have big:a≤chooseCopy T v k-chooseCopy S v k:=by simpa only [chooseCopy,ite_eq_left kt,ite_eq_right ks] using marked.1
    have diam(j:Fin N):|chooseCopy T v j-chooseCopy S v j|≤A:=by
      by_cases good:v j∈boundedGood a A
      · obtain ⟨lo,hi⟩:=good
        dsimp only [chooseCopy]
        split_ifs <;>rw [abs_le] <;>constructor <;>linarith only [lo,hi,ha,A0]
      · simp only [chooseCopy,(bg j good).symm,sub_self,abs_zero,A0]
    have p:=lacunary_first_gap k _ _ ux rx ha.le A0 price same big diam
    have dN:d^N≤(u x)^k.val:=(pow_le_pow_of_le_one d0 (dr.trans r1.le) k.isLt.le).trans (pow_le_pow_left₀ d0 (rng x hx).1 _)
    change -δ≤B x+_ at hS
    change B x+_≤δ at hT
    linarith only [p,mul_le_mul_of_nonneg_left dN (by positivity : 0 ≤ a/2),gap,hS,hT]
  by_cases ks:k∈s
  · have kt:k∉t:=by intro h;exact fail ⟨fun _=>h,fun _=>ks⟩
    exact general t s (fun j hj=>(old j hj).symm) (fun j h=>(agree j h).symm) kt ks ht hs
  · have kt:k∈t:=by by_contra h;exact fail ⟨fun q=>False.elim (ks q),fun q=>False.elim (h q)⟩
    exact general s t old agree ks kt hs ht
#print axioms sparse_mask_injective
end KiwiLean.R033
