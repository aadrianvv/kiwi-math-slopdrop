import KiwiLean.R398.MirrorProbability

/-! Three finite mirror doublings turn the exact rhombus symmetry
into a long-direction crossing of an axis rectangle of aspect
16:15. No Cardy or rectangle RSW premise is needed. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

private theorem normalized_mirror_double {s : ℕ} (hs : 0 < s) {b K : ℤ}
    (hK : K ≤ (s:ℤ)) (hB : b ≤ 3*(s:ℤ)) :
    ((siteLaw critical).real (skewAcross (s:ℤ) (2*(s:ℤ)) ((s:ℤ)-K) ((s:ℤ)+b+K))/2)^2 ≤
      (siteLaw critical).real (skewAcross (2*(s:ℤ)) (4*(s:ℤ)) (2*(s:ℤ)-(K+2)) (2*(s:ℤ)+b+(K+2))) := by
  let lo := (s:ℤ)-K-2
  let hi := (s:ℤ)+b+K+2
  have box : skewSites (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2) ⊆ attachmentRectangle s := by
    intro z hz
    have e₁ : (s:ℤ) ≤ z.1 := hz.1
    have e₂ : z.1 ≤ 2*(s:ℤ) := hz.2.1
    have b₁ : lo+2 ≤ z.1+2*z.2 := hz.2.2.1
    have b₂ : z.1+2*z.2 ≤ hi-2 := hz.2.2.2
    exact ⟨⟨e₁,e₂⟩,by change -(3*(s:ℤ)) ≤ z.2 ∧ z.2 ≤ 3*(s:ℤ); dsimp [lo,hi] at b₁ b₂; omega⟩
  have height (z : Site) (hz : z ∈ skewSites (s:ℤ) (3*(s:ℤ)) lo hi) :
      -(6*(s:ℤ)) ≤ z.2 ∧ z.2 < 6*(s:ℤ) := by
    have e₁ : (s:ℤ) ≤ z.1 := hz.1
    have e₂ : z.1 ≤ 3*(s:ℤ) := hz.2.1
    have b₁ : lo ≤ z.1+2*z.2 := hz.2.2.1
    have b₂ : z.1+2*z.2 ≤ hi := hz.2.2.2
    dsimp [lo,hi] at b₁ b₂
    omega
  have H := skew_mirror_doubling hs lo hi box height
  have sub : shiftConfig ((s:ℤ),0) ⁻¹' skewAcross (s:ℤ) (3*(s:ℤ)) lo hi ⊆
      skewAcross (2*(s:ℤ)) (4*(s:ℤ)) (2*(s:ℤ)-(K+2)) (2*(s:ℤ)+b+(K+2)) := by
    intro ω h
    convert shift_skewAcross (s:ℤ) h using 2 <;> (try dsimp [lo,hi]) <;> omega
  have loc : SiteLocal (skewSites (s:ℤ) (3*(s:ℤ)) lo hi) (skewAcross (s:ℤ) (3*(s:ℤ)) lo hi) := by
    intro ω ν he
    have he' : openSites ω ∩ skewSites (s:ℤ) (3*(s:ℤ)) lo hi =
        openSites ν ∩ skewSites (s:ℤ) (3*(s:ℤ)) lo hi := by
      ext z
      exact ⟨fun h => ⟨(he z h.2).symm.trans h.1,h.2⟩,fun h => ⟨(he z h.2).trans h.1,h.2⟩⟩
    simp only [skewAcross,mem_ofPred_eq,he']
  have mass := ((measurePreserving_shiftConfig critical ((s:ℤ),0)).measureReal_preimage
    (loc.measurableSet (finite_skewSites _ _ _ _)).nullMeasurableSet).symm
  have eqlo : lo+2=(s:ℤ)-K := by dsimp [lo]; omega
  have eqhi : hi-2=(s:ℤ)+b+K := by dsimp [hi]; omega
  rw [eqlo,eqhi] at H
  exact (H.trans mass.le).trans (measureReal_mono sub)

private theorem halfSq_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : (a/2)^2 ≤ (b/2)^2 :=
  (sq_le_sq₀ (div_nonneg ha (by norm_num)) (div_nonneg (ha.trans h) (by norm_num))).mpr
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem skew_base (m : ℕ) (hm : 0 < m) :
    1/2 ≤ (siteLaw critical).real (skewAcross (m:ℤ) (2*(m:ℤ)) (m:ℤ) (4*(m:ℤ))) := by
  have h := (critical_square_crossing_half hm).symm.le.trans (horizontalRect_shift_lower (m:ℤ) 0 m m)
  refine h.trans (measureReal_mono ?_)
  rintro ω ⟨l,r,hl,hr,p⟩
  refine ⟨l,r,hl,by omega,p.mono ?_⟩
  intro z hz
  have h₁ : (m:ℤ) ≤ z.1 := hz.2.1.1
  have h₂ : z.1 ≤ (m:ℤ)+(m:ℤ) := hz.2.1.2
  have h₃ : 0 ≤ z.2 := hz.2.2.1
  have h₄ : z.2 ≤ 0+(m:ℤ) := hz.2.2.2
  exact ⟨hz.1,by change (m:ℤ) ≤ z.1 ∧ z.1 ≤ 2*(m:ℤ) ∧ (m:ℤ) ≤ z.1+2*z.2 ∧ z.1+2*z.2 ≤ 4*(m:ℤ); omega⟩

private theorem skew_third (k : ℕ) (hk : 2 ≤ k) :
    1/4194304 ≤ (siteLaw critical).real
      (skewAcross (16*(k:ℤ)) (32*(k:ℤ)) (16*(k:ℤ)-6) (22*(k:ℤ)+6)) := by
  let μ := siteLaw critical
  let E (j : ℕ) : Set Config :=
    skewAcross (((2^(j+1)*k : ℕ):ℤ)) (2*((2^(j+1)*k : ℕ):ℤ))
      (((2^(j+1)*k : ℕ):ℤ)-2*(j:ℤ)) (((2^(j+1)*k : ℕ):ℤ)+6*(k:ℤ)+2*(j:ℤ))
  have base : 1/2 ≤ μ.real (E 0) := by
    have H := skew_base (2*k) (by omega)
    convert H using 3 <;> norm_num [E]
    ring
  have step (j : ℕ) (hj : j ≤ 2) : (μ.real (E j)/2)^2 ≤ μ.real (E (j+1)) := by
    have S : 2*k ≤ 2^(j+1)*k := by
      have hh : 2 ≤ 2^(j+1) := by
        calc
          2 = 2^1 := by norm_num
          _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.mul_le_mul_right k hh
    have H := normalized_mirror_double (s := 2^(j+1)*k) (b := 6*(k:ℤ)) (K := 2*(j:ℤ))
      (by omega) (by omega) (by omega)
    have ee : ((2^(j+1+1)*k : ℕ):ℤ) = 2*((2^(j+1)*k : ℕ):ℤ) := by
      rw [pow_succ]
      push_cast
      ring
    have ee₂ : (2:ℤ)*(2*((2^(j+1)*k : ℕ):ℤ)) = 4*((2^(j+1)*k : ℕ):ℤ) := by ring
    have ee₃ : (2:ℤ)*((j:ℤ)+1) = 2*(j:ℤ)+2 := by ring
    simp only [E,ee,Nat.cast_add,Nat.cast_one,ee₂,ee₃]
    exact H
  have p1 := (halfSq_mono (by norm_num : 0 ≤ (1/2:ℝ)) base).trans (step 0 (by omega))
  have p2 := (halfSq_mono (by norm_num : 0 ≤ ((1/2:ℝ)/2)^2) p1).trans (step 1 (by omega))
  have p3 := (halfSq_mono (by positivity : 0 ≤ (((1/2:ℝ)/2)^2/2)^2) p2).trans (step 2 (by omega))
  convert p3 using 3 <;> norm_num [E] <;> omega

private theorem grown_subset_rect {k : ℕ} (hk : 2 ≤ k) :
    skewAcross (16*(k:ℤ)) (32*(k:ℤ)) (16*(k:ℤ)-6) (22*(k:ℤ)+6) ⊆
      horizontalRect (16*(k:ℤ)) (-(8*(k:ℤ))-3) (16*k) (15*k) := by
  rintro ω ⟨l,r,hl,hr,p⟩
  refine ⟨l,r,hl,by omega,p.mono ?_⟩
  intro z hz
  have h₁ : 16*(k:ℤ) ≤ z.1 := hz.2.1
  have h₂ : z.1 ≤ 32*(k:ℤ) := hz.2.2.1
  have h₃ : 16*(k:ℤ)-6 ≤ z.1+2*z.2 := hz.2.2.2.1
  have h₄ : z.1+2*z.2 ≤ 22*(k:ℤ)+6 := hz.2.2.2.2
  refine ⟨hz.1,⟨⟨h₁,by change z.1≤16*(k:ℤ)+((16*k:ℕ):ℤ); omega⟩,?_⟩⟩
  change -(8*(k:ℤ))-3 ≤ z.2 ∧ z.2 ≤ -(8*(k:ℤ))-3+((15*k:ℕ):ℤ)
  omega

theorem grown_crossing_lower {k : ℕ} (hk : 2 ≤ k) :
    1/4194304 ≤ (siteLaw critical).real
      (horizontalRect (16*(k:ℤ)) (-(8*(k:ℤ))-3) (16*k) (15*k)) :=
  (skew_third k hk).trans (measureReal_mono (grown_subset_rect hk))

#print axioms grown_crossing_lower

end
end KiwiLean.R398.Arm

