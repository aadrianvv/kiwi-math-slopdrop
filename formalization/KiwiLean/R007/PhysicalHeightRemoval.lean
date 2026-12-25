import KiwiLean.R007.ReferenceDyadicExhaustion
/-! Remove a finite soft wall using a single whole-path relative error estimate
on each larger wall. The normalization is the hard reference's rare mass,
never an additive probability of error independent of that rare event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal

theorem physical_height_escape {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {A:ℕ→Set Ω}{B:Set Ω} (mono:Monotone A) (ex:∀w∈B,∃m,w∈A m)
    (me:∀m,MeasurableSet (A m)){Z C v G d:ℝ}
    (Z0:0≤Z)(C0:0≤C)(v0:0≤v)(G0:0≤G)(dp:0<d)(vd:v<d)
    (cap:∀m,ν.real (A m)≤Z*C*v^m)
    (err:∀m,(ν.restrict (A (m+1))).real (B\A m)≤ν.real (A (m+1))*G/d^m)(h:ℕ):
    ν.real (B\A h)≤(Z*C*v*G)*(v/d)^h/(1-v/d):=by
  apply geometric_height_exhaustion ν mono ex (by positivity) (div_nonneg v0 dp.le) ((div_lt_one dp).mpr vd)
  intro m
  have E: ((B\A m)∩A (m+1))=((B∩A (m+1))\A m):=by
    ext x;constructor
    · rintro ⟨⟨xb,xa⟩,xv⟩;exact ⟨⟨xb,xv⟩,xa⟩
    · rintro ⟨⟨xb,xv⟩,xa⟩;exact ⟨⟨xb,xa⟩,xv⟩
  have F:=err m
  rw [measureReal_restrict_apply' (me (m+1)),E] at F
  apply F.trans
  calc _≤(Z*C*v^(m+1))*G/d^m:=div_le_div_of_nonneg_right
           (mul_le_mul_of_nonneg_right (cap _) G0) (pow_nonneg dp.le _)
       _=_:=by rw [pow_succ,div_pow];ring

theorem physical_height_upper {Ω:Type*}[MeasurableSpace Ω](ν:Measure Ω)[IsFiniteMeasure ν]
    {A B:Set Ω}{Z c h:ℝ}(cap:ν.real A≤c*Z)(escape:ν.real (B\A)≤h*Z):
    ν.real B≤(c+h)*Z:=by
  have sub:B⊆A∪(B\A):=by
    intro w wb;by_cases p:w∈A
    · exact Or.inl p
    · exact Or.inr ⟨wb,p⟩
  exact (measureReal_mono sub (measure_ne_top ν _)).trans
    ((measureReal_union_le ..).trans ((add_le_add cap escape).trans_eq (by ring)))

#print axioms physical_height_escape
#print axioms physical_height_upper
end KiwiLean.R007.Gaussian
