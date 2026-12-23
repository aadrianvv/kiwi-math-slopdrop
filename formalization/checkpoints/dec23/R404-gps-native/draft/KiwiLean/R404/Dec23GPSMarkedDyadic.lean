import KiwiLean.R404.Dec23GPSDyadicWeights
import KiwiLean.R404.Dec23GPSDyadicCount
import KiwiLean.R404.Dec23GPSFiniteRecurrence
import KiwiLean.R404.Dec23GPSArmBootstrap

/-! The actual discrete comparison in GPS 8.4. The only *static* input
is an upper bound for genuine critical mixed-word annuli. The developing
event quantifies over arbitrary color changes at the active vertices:
no relative stability in the marked environment is an input. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def staticEvent (s t : ℕ) : Set Config := {w | ∃σ:Nolin.MixedWord 4,w∈Nolin.relaxedEvent σ s t}

def bill (a : ℝ) (p q : Bias) (i j n : ℕ) := (4/a)^n*
  normalized a p q 0 (n-3)*normalized a p q i (n-3)*normalized a p q (n+2) j

theorem marked_dyadic_recurrence (a A : ℝ) (p q : Bias) (ap : 1≤a) (A0 : 1≤A)
    (coef : 25*a^8≤A) (i j : ℕ) (wide : i+5<j)
    (static : (siteLaw p).real (staticEvent (4*2^i) (2^(j-3)))≤A*(a^i/a^j)) :
    normalized a p q i j ≤ A+A*q.val*∑n∈Ico i j,bill a p q i j n := by
  let s:ℕ:=2^i;let t:ℕ:=2^j
  let S:=4*s
  let T:ℕ:=2^(j-3)
  have spos : 1≤s := Nat.one_le_pow _ _ (by decide)
  have Tpos : 1≤T := Nat.one_le_pow _ _ (by decide)
  have t8 : t=8*T := by
    change 2^j=8*2^(j-3)
    conv_lhs=>rw [show j=(j-3)+3 by omega,pow_add]
    omega
  have muls : 8*s≤T := by
    have H := Nat.pow_le_pow_right (by decide : 0<2) (show i+3≤j-3 by omega)
    rw [pow_add] at H; norm_num only [s,T,show (2:ℕ)^3=8 by decide,mul_comm (8:ℕ)] at H ⊢; exact H
  let set := armZone 0 s t
  let bad : PairEvent := {b | wildcard 0 s t b.1 b.2 ∧ ¬wildcard 0 S T b.1 (fun _=>false)}
  let mid := staticEvent S T
  have union : set⊆(Prod.fst ⁻¹' mid)∪bad := by
    intro b h
    by_cases st : wildcard 0 S T b.1 (fun _=>false)
    · apply Or.inl
      obtain ⟨σ,word⟩:=static_mixed_bound (by dsimp [S];omega : 1≤S) (by dsimp [S];omega : S+1<T) st
      exact ⟨σ,by simpa only [show shiftConfig 0 b.1=b.1 by funext z;simp [shiftConfig]] using word⟩
    · exact Or.inr ⟨h,st⟩
  let μ:=(siteLaw p).prod (siteLaw q)
  have price := finite_three_zone_recurrence (s:=s) (S:=S) (t:=t) (T:=T) le_rfl Tpos (by omega)
    (fun z=>2^idx z) idx_control p q
  have index (z : middleSites S T) : idx z∈Finset.Ico i j := by
    have x : z.val∈band 0 S T := (finite_band _ _ _).mem_toFinset.mp z.prop
    have range:=idx_control z
    have zlo : S<latticeDist 0 z := lt_of_not_ge x.2
    have zhi : latticeDist 0 z≤T := x.1
    refine Finset.mem_Ico.mpr ⟨?_,Nat.log_lt_of_lt_pow (by omega) (by omega : latticeDist 0 z<t)⟩
    by_contra! h
    have H := Nat.pow_le_pow_right (by decide : 0<2) h.le
    change 2^idx z≤s at H
    dsimp only [S] at zlo;omega
  have aa : 0<a := zero_lt_one.trans_le ap
  have zbd : μ.real bad≤(25*a^8*q.val*(a^i/a^j))*∑n∈Ico i j,bill a p q i j n := by
    refine (price.trans (Finset.sum_le_sum (fun z _=>fee_weight p q a ap i j (idx z) z.val))).trans ?_
    apply (dyadic_sum_on S T (Ico i j) index _ (innerWeight_pos aa p q i j)).trans_eq
    rw [Finset.mul_sum];exact Finset.sum_congr rfl fun n _=>counted_weight a p q i j n
  have pre : μ.real (Prod.fst ⁻¹' mid)=(siteLaw p).real mid := by
    change μ.real (mid ×ˢ Set.univ)=_
    rw [measureReal_prod_prod,probReal_univ,mul_one]
  have H := ((measureReal_mono (μ:=μ) union).trans (measureReal_union_le _ _)).trans (add_le_add (pre.le.trans static) zbd)
  have Xpos (k l : ℕ) : 0≤normalized a p q k l := zero_le_one.trans (le_max_left _ _)
  have non : 0≤∑n∈Ico i j,bill a p q i j n := Finset.sum_nonneg fun n _=>by
    unfold bill;exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Xpos _ _)) (Xpos _ _)) (Xpos _ _)
  have h := mul_le_mul_of_nonneg_left H (show 0≤a^j/a^i by positivity)
  have idn : (a^j/a^i)*(A*(a^i/a^j)+(25*a^8*q.val*(a^i/a^j))*∑n∈Ico i j,bill a p q i j n)
      =A+(25*a^8*q.val)*(∑n∈Ico i j,bill a p q i j n) := by field_simp <;> ring
  have nn := mul_nonneg (mul_nonneg (zero_le_one.trans A0) q.property.1) non
  refine max_le (by linarith only [A0,nn]) ?_
  exact (h.trans_eq idn).trans (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef q.property.1) non) A)

theorem marked_normalized_bound (a A : ℝ) (p q : Bias) (a1 : 1≤a) (a4 : a<4) (A1 : 1≤A)
    (coef : 25*a^8≤A) (short : a^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw p).real (staticEvent (4*2^i) (2^(j-3)))≤A*(a^i/a^j))
    (J : ℕ) (small : q.val*(4/a)^J*(2*A)^3≤4/a-1) :
    ∀j≤J,∀i,normalized a p q i j≤2*A := by
  have ap : 0<a := zero_lt_one.trans_le a1
  exact GPSArms.dyadic_bootstrap (normalized a p q)
    (fun _ _=>zero_le_one.trans (le_max_left _ _)) q.property.1 (zero_lt_one.trans_le A1)
    ((one_lt_div ap).mpr a4) J small (fun i j near=>(normalized_short a a1 p q near).trans short)
    (fun i j h=>marked_dyadic_recurrence a A p q a1 A1 coef i j h (static i j h))

theorem marked_dyadic_comparison (a A : ℝ) (p q : Bias) (a1 : 1≤a) (a4 : a<4) (A1 : 1≤A)
    (coef : 25*a^8≤A) (short : a^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw p).real (staticEvent (4*2^i) (2^(j-3)))≤A*(a^i/a^j))
    (J : ℕ) (small : q.val*(4/a)^J*(2*A)^3≤4/a-1) :
    ∀j≤J,∀i,raw p q (2^i) (2^j)≤(a^i/a^j)*(2*A) := by
  have ap : 0<a := zero_lt_one.trans_le a1
  have bd:=marked_normalized_bound a A p q a1 a4 A1 coef short static J small
  intro j hj i
  exact (dyadic_bound a p q ap i j).trans (mul_le_mul_of_nonneg_left (bd j hj i) (by positivity))
#print axioms marked_dyadic_comparison
end KiwiLean.R404.Triangular.GPSLocal
