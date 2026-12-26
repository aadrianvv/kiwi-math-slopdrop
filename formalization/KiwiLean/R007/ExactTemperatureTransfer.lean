import KiwiLean.R007.ExactTemperatureCuts
/-! Multiplicative two-sided same-side change-of-temperature estimate for
the ORIGINAL partition sign event. The union error is a joint error
on one common geometry, never a conditional-independence assertion. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.Switch.Bump
open scoped ENNReal NNReal Classical

def event (d:ℕ):Set (ArrayPair d):=margin (fun _=>0) 0

def dose (d:ℕ)(a M b t u:ℝ):=2*(d+1)*exp (-t*u+t^2*∑i:Fin d,4*rvar a (((i.val:ℝ)+1)/M) b)
def fee (s:ℕ) (u Z:ℝ):=exp (s*((u+s)/Z))
def miss (m:ℕ) (u:ℝ):=2*exp (-(u^2)/(2*(m:ℝ)/4))

theorem accepted_iff {d:ℕ} (v:ArrayPair d): v∈event d ↔∀k≤d,0≤ rdgap k v := by
  constructor
  · intro h k hk;have A:=h k hk
    change 0+(0:ℕ)*(_ :ℝ)≤2*rdgap k v at A
    simpa using A
  · intro h k hk;change 0+(0:ℕ)*(_ :ℝ)≤2*rdgap k v
    simpa using h k hk

theorem two_sided_actual {d:ℕ}{a M b t u:ℝ}(p:0<M)(pa:0<a)(a2:a≤2)
    (hb:∀i:Fin d,((i.val:ℝ)+1)/M≤b)(hab:∀i:Fin d,((i.val:ℝ)+1)/M/a≤b)
    (pt:0≤t)(st:t≤1/4) (s:ℕ)(bu:2*u≤a*s)(bv:2*u≤s)
    (J:Finset (Fin d))(late:∀j∈J,d≤2*(j.val+1))(v:ℝ)(vp:0≤v)
    (z₀:0<KiwiLean.R007.Switch.center (boltzTilt M p) J)(z₁:0<KiwiLean.R007.Switch.center (boltzTilt (a*M) (mul_pos pa p)) J) :
    let q:=boltzTilt M p;let q':=boltzTilt (a*M) (mul_pos pa p)
    let e:=(pairLaw q d).real (event d); let e':=(pairLaw q' d).real (event d)
    let D:=dose d a M b t u
    e≤fee s v (KiwiLean.R007.Switch.center q J)*(e'+D)+miss J.card v ∧
    e'≤fee s v (KiwiLean.R007.Switch.center q' J)*(e+D)+miss J.card v :=by
  intro q q' e e' D
  let μ:=pairedRow d
  let f:=@decoded M d
  let g:=@decoded (a*M) d
  let A:=@margin d (fun _=>0) s
  let B:Set (Fin d→ℝ×ℝ):={z|∃k:Fin (d+1),u≤|(rdgap k.val (g z)-a*rdgap k.val (f z))/(k.val:ℝ)|}
  have bd:μ.real B≤D:=simultaneous p pa a2 hb hab pt st u
  have prom (k:ℕ)(hk:k≤d)(z:Fin d→ℝ×ℝ)(hn:z∉B)(nk:0<k):
      |rdgap k (g z)-a*rdgap k (f z)| < u*k:=by
    have H:=lt_of_not_ge (show ¬u≤|(rdgap k (g z)-a*rdgap k (f z))/(k:ℝ)| from fun h=>hn ⟨⟨k,by omega⟩,h⟩)
    rwa [abs_div,abs_of_pos (by exact_mod_cast nk : (0:ℝ)<k),div_lt_iff₀ (by exact_mod_cast nk : (0:ℝ)<k)] at H
  have m₀:=row_actual M p d
  have m₁:=row_actual (a*M) (mul_pos pa p) d
  have get {f':(Fin d→ℝ×ℝ)→ArrayPair d}{ν:Measure (ArrayPair d)} (mp:MeasurePreserving f' μ ν) (S:Set (ArrayPair d)):
      μ.real (f' ⁻¹' S)=ν.real S:=congrArg ENNReal.toReal (mp.measure_preimage (Set.to_countable S).measurableSet.nullMeasurableSet)
  have b₀:(pairLaw q d).real A≤e'+D:=by
    rw [←get m₀ A]
    have sub:f ⁻¹' A⊆g ⁻¹' event d ∪ B:=by
      intro z hz;by_cases he:z∈B
      · exact Or.inr he
      apply Or.inl
      apply (accepted_iff _).mpr
      intro k hk;by_cases nk:k=0
      · subst k;simp [rdgap,cappedMass]
      have r:=(abs_lt.mp (prom k hk z he (Nat.pos_of_ne_zero nk))).1
      have ht:(s:ℝ)*k≤2*rdgap k (f z):=by simpa only [zero_add,rdgap] using hz k hk
      have t1:=mul_le_mul_of_nonneg_left ht pa.le
      have t2:=mul_le_mul_of_nonneg_right bu (Nat.cast_nonneg (α:=ℝ) k)
      nlinarith only [r,t1,t2]
    exact ((measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)).trans (add_le_add (get m₁ (event d)).le bd)
  have b₁:(pairLaw q' d).real A≤e+D:=by
    rw [←get m₁ A]
    have sub:g ⁻¹' A⊆f ⁻¹' event d ∪ B:=by
      intro z hz;by_cases he:z∈B
      · exact Or.inr he
      apply Or.inl;apply (accepted_iff _).mpr
      intro k hk;by_cases nk:k=0
      · subst k;simp [rdgap,cappedMass]
      have r:=(abs_lt.mp (prom k hk z he (Nat.pos_of_ne_zero nk))).2
      have ht:(s:ℝ)*k≤2*rdgap k (g z):=by simpa only [zero_add,rdgap] using hz k hk
      have t2:=mul_le_mul_of_nonneg_right bv (Nat.cast_nonneg (α:=ℝ) k)
      exact nonneg_of_mul_nonneg_right (by nlinarith only [r,ht,t2]:0≤a*rdgap k (f z)) pa
    exact ((measureReal_mono (μ:=μ) sub).trans (measureReal_union_le _ _)).trans (add_le_add (get m₀ (event d)).le bd)
  exact ⟨(shift_price q J late z₀ (fun _=>0) s v vp).trans (add_le_add_left (mul_le_mul_of_nonneg_left b₀ (exp_pos _).le) _),
    (shift_price q' J late z₁ (fun _=>0) s v vp).trans (add_le_add_left (mul_le_mul_of_nonneg_left b₁ (exp_pos _).le) _)⟩

#print axioms two_sided_actual
end KiwiLean.R007.BlockFourier.Temperature
