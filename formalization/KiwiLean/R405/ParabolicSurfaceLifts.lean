import KiwiLean.R405.AffineNormality
import KiwiLean.R405.AntiAffineJordan
import KiwiLean.R405.CompactCoveringLifts
import KiwiLean.R405.ForwardStageDynamics
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-! # Uniformly normal plane covering-lift alternatives
A consolidated native certificate; the component headings locate the ingredients. -/

/-! # Exact deck transformations and normalized universal-cover lifts
Transitivity is constructed from based lifts of the actual projection in both
directions, not taken as an extra normal-cover hypothesis. Free action and
matching arbitrary lifted maps are consequences of uniqueness on a connected
space. This applies to every universal cover used in the real-oval proof. -/
namespace KiwiLean.R405.ParabolicCertificate
open Function Topology
noncomputable section

theorem universal_deck_transitive {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    {x y : E} (he : p x=p y) : ∃ t : deck p, (t : E ≃ₜ E) x=y := by
  let P : C(E,X) := ⟨p,hp.continuous⟩
  obtain ⟨F,⟨F0,hF⟩,_⟩ := hp.existsUnique_continuousMap_lifts P x y he.symm
  obtain ⟨G,⟨G0,hG⟩,_⟩ := hp.existsUnique_continuousMap_lifts P y x he
  have hf (w:E) : p (F w)=p w := congrFun hF w
  have hg (w:E) : p (G w)=p w := congrFun hG w
  have hGF : (⇑G ∘ ⇑F)=id := hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
    (funext fun w => (hg (F w)).trans (hf w)) x (show G (F x)=x by rw [F0,G0])
  have hFG : (⇑F ∘ ⇑G)=id := hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
    (funext fun w => (hf (G w)).trans (hg w)) y (show F (G y)=y by rw [G0,F0])
  let D : E ≃ₜ E := {
    toFun := F
    invFun := G
    left_inv := congrFun hGF
    right_inv := congrFun hFG
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }
  exact ⟨⟨D,funext hf⟩,F0⟩

theorem deck_fix_implies_id {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [PreconnectedSpace E] {p : E → X} (hp : IsCoveringMap p) (D : deck p) (x:E)
    (hx : (D : E ≃ₜ E) x=x) : ∀ w, (D : E ≃ₜ E) w=w := by
  intro w
  exact congrFun (hp.eq_of_comp_eq (D : E ≃ₜ E).continuous continuous_id D.2 x hx) w

theorem lift_comparison_by_deck {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] [PreconnectedSpace A] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) (a:A) {F G : A → E} (hf : Continuous F)
    (hg : Continuous G) (he : p∘F=p∘G) : ∃ t : deck p, ∀ w, (t : E ≃ₜ E) (F w)=G w := by
  obtain ⟨t,ht⟩ := universal_deck_transitive hp (congrFun he a)
  have he' : p ∘ ((t : E ≃ₜ E) ∘ F)=p ∘ G := funext fun w =>
    (congrFun t.2 (F w)).trans (congrFun he w)
  exact ⟨t,congrFun (hp.eq_of_comp_eq ((t : E ≃ₜ E).continuous.comp hf) hg he' a ht)⟩

theorem actual_involution_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → X} (hp : IsCoveringMap p)
    {j : X → X} (hj : Continuous j) (hi : Involutive j) (x:E) (hx : j (p x)=p x) :
    ∃ J : E → E, Continuous J ∧ Involutive J ∧ J x=x ∧ ∀ z, p (J z)=j (p z) := by
  let Q : C(E,X) := ⟨j∘p,hj.comp hp.continuous⟩
  obtain ⟨J,⟨h0,hJ⟩,_⟩ := hp.existsUnique_continuousMap_lifts Q x x hx.symm
  have eq (z:E) : p (J z)=j (p z) := congrFun hJ z
  have e : (⇑J ∘ ⇑J)=id := hp.eq_of_comp_eq (J.continuous.comp J.continuous) continuous_id
    (funext fun w => (eq (J w)).trans ((congrArg j (eq w)).trans (hi (p w))))
    x (show J (J x)=x by rw [h0,h0])
  exact ⟨J,J.continuous,congrFun e,h0,eq⟩

theorem collection_fixed_on_lift {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E]
    [TopologicalSpace X] [PreconnectedSpace A] {p : E → X} (hp : IsCoveringMap p)
    {j : X → X} {J : E → E} (H : Continuous J) (e : ∀ z, p (J z)=j (p z))
    (k : A → E) (ck : Continuous k) (a : A) (fix : J (k a)=k a)
    (real : ∀ w, j (p (k w))=p (k w)) : ∀ w, J (k w)=k w :=
  congrFun (hp.eq_of_comp_eq (H.comp ck) ck (funext fun w => (e (k w)).trans (real w)) a fix)

#print axioms universal_deck_transitive
#print axioms lift_comparison_by_deck
#print axioms actual_involution_lift
end
end KiwiLean.R405.ParabolicCertificate



/-! # A homeomorphism of the genuine real circle has lift increment exactly ±1
The circle lift and its inverse are produced from the actual universal covering
map of ℝ/ℤ. Their matching based fiber makes their composite the identity by
uniqueness. The two integer increments therefore multiply to one. -/
namespace KiwiLean.R405.ParabolicCertificate
open Function Topology

theorem real_circle_lift_period {u : ℝ → ℝ} (hc : Continuous u) {f : AddCircle (1:ℝ)→AddCircle 1}
    (hu : ∀ t:ℝ, (u t : AddCircle (1:ℝ))=f t) :
    ∃ d:ℤ, ∀ t:ℝ, u (t+1)=u t+d := by
  let p : ℝ→AddCircle (1:ℝ) := (↑)
  have he : (↑(u 1-u 0) : AddCircle (1:ℝ))=0 := by
    rw [AddCircle.coe_sub,hu,hu,AddCircle.coe_period,AddCircle.coe_zero,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp he
  have hk' : (k:ℝ)=u 1-u 0 := by simpa only [zsmul_eq_mul,mul_one] using hk
  have hpk : ((k:ℝ):AddCircle (1:ℝ))=0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨k,by simp [zsmul_eq_mul]⟩
  have hP : p ∘ (fun t:ℝ => u (t+1))=p ∘ (fun t:ℝ => u t+k) := by
    funext t
    change (↑(u (t+1)):AddCircle (1:ℝ))=↑(u t+(k:ℝ))
    rw [hu,AddCircle.coe_add_period,AddCircle.coe_add,hu,hpk,add_zero]
  have H := (AddCircle.isCoveringMap_coe (1:ℝ)).eq_of_comp_eq
     (hc.comp (continuous_id.add continuous_const)) (hc.add continuous_const) hP 0 (by
       change u (0+1)=u 0+(k:ℝ); rw [zero_add,hk']; ring)
  exact ⟨k,congrFun H⟩

theorem real_circle_integer_shift {u : ℝ→ℝ} {a:ℝ} (hu : ∀ t, u (t+1)=u t+a) (x:ℝ) (k:ℤ) :
    u (x+(k:ℝ))=u x+(k:ℝ)*a := by
  have h : Periodic (fun w:ℝ => u w-w*a) 1 := by
    intro w
    change u (w+1)-(w+1)*a=u w-w*a
    rw [hu]; ring
  have H := h.int_mul k x
  simp only [mul_one] at H
  linear_combination H

theorem real_circle_homeomorph_lift (f : AddCircle (1:ℝ) ≃ₜ AddCircle 1) (b:ℝ)
    (hb : (b:AddCircle (1:ℝ))=f 0) :
    ∃ U : ℝ→ℝ, Continuous U ∧ U 0=b ∧ (∀ t:ℝ, (U t:AddCircle (1:ℝ))=f t) ∧
       ((∀ t, U (t+1)=U t+1) ∨ ∀ t, U (t+1)=U t-1) := by
  let p : ℝ → AddCircle (1:ℝ) := (↑)
  have hp := AddCircle.isCoveringMap_coe (1:ℝ)
  let A : C(ℝ,AddCircle (1:ℝ)) := ⟨f ∘ p,f.continuous.comp hp.continuous⟩
  obtain ⟨U,⟨U0,hU⟩,_⟩ := hp.existsUnique_continuousMap_lifts A (0:ℝ) b (by simpa [A,p] using hb)
  let B : C(ℝ,AddCircle (1:ℝ)) := ⟨f.symm ∘ p,f.symm.continuous.comp hp.continuous⟩
  obtain ⟨V,⟨Vb,hV⟩,_⟩ := hp.existsUnique_continuousMap_lifts B b (0:ℝ)
    (by simp [B,p,hb])
  have u (t:ℝ) : (U t:AddCircle (1:ℝ))=f t := congrFun hU t
  have v (t:ℝ) : (V t:AddCircle (1:ℝ))=f.symm t := congrFun hV t
  have hvu : (⇑V ∘ ⇑U)=id := hp.eq_of_comp_eq (V.continuous.comp U.continuous) continuous_id
    (funext fun t => (v (U t)).trans ((congrArg f.symm (u t)).trans (f.symm_apply_apply _)))
    0 (show V (U 0)=0 by rw [U0,Vb])
  obtain ⟨d,hd⟩ := real_circle_lift_period U.continuous u
  obtain ⟨e,he⟩ := real_circle_lift_period V.continuous v
  have h1 : (d:ℝ)*(e:ℝ)=1 := by
    have H := real_circle_integer_shift he (U 0) d
    have D := hd 0
    rw [zero_add] at D
    rw [← D,show V (U 1)=1 from congrFun hvu 1,show V (U 0)=0 from congrFun hvu 0,zero_add] at H
    exact H.symm
  have hZ : d*e=(1:ℤ) := by exact_mod_cast h1
  refine ⟨U,U.continuous,U0,u,?_⟩
  rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨e,hZ⟩) with hd1|hd1
  · exact Or.inl (fun t => by simpa [hd1] using hd t)
  · exact Or.inr (fun t => by simpa [hd1,sub_eq_add_neg] using hd t)

#print axioms real_circle_homeomorph_lift
end KiwiLean.R405.ParabolicCertificate



/-! # The real lift carries a genuine nonzero translation period
The lift of the *whole* real oval is fixed by an actual anti-affine map. Its
monodromy cannot vanish: otherwise the lift itself would be an embedded
circle fixed pointwise. It covers the whole fixed line by the intermediate
value theorem, and every parallel deck translation is an integer multiple of
that very period. No discrete-subgroup or annulus classification is needed. -/
namespace KiwiLean.R405.ParabolicCertificate
open Set Filter Function Topology Complex
open scoped ComplexConjugate

theorem real_lift_monodromy_ne {X : Type*} (π₀ : ℂ→X)
    (K : AddCircle (1:ℝ)→X) (hi : Injective K) (κ : ℝ→ℂ) (hc : Continuous κ)
    (hp : ∀ t:ℝ, π₀ (κ t)=K t) {a b τ : ℂ}
    (hfix : ∀ t, a*conj (κ t)+b=κ t) (hshift : ∀ t, κ (t+1)=κ t+τ) :
    τ≠0 := by
  rintro rfl
  have hp₁ : Periodic κ 1 := fun t => by simpa using hshift t
  let L : AddCircle (1:ℝ) → ℂ := hp₁.lift
  have hL : Continuous L := isQuotientMap_quotient_mk'.continuous_iff.mpr hc
  have hproj (w : AddCircle (1:ℝ)) : π₀ (L w)=K w := by
    induction w using Quotient.inductionOn' with | _ t => exact hp t
  have hLfix (w : AddCircle (1:ℝ)) : a*conj (L w)+b=L w := by
    induction w using Quotient.inductionOn' with | _ t => exact hfix t
  have hLi : Injective L := fun x y h => hi ((hproj x).symm.trans ((congrArg π₀ h).trans (hproj y)))
  let e := AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero
  exact anti_affine_not_fix_jordan (hK:=hL.comp e.symm.continuous)
    (hi:=hLi.comp e.symm.injective) a b (fun w => hLfix (e.symm w))

theorem lifted_period_integer_values (κ : ℝ→ℂ) {τ:ℂ}
    (hshift : ∀ t, κ (t+1)=κ t+τ) (n:ℤ) :
    κ (n:ℝ)=κ 0+(n:ℂ)*τ := by
  have hp : Periodic (fun t:ℝ => κ t-(t:ℂ)*τ) 1 := by
    intro x
    change κ (x+1)-((x+1:ℝ):ℂ)*τ=κ x-(x:ℂ)*τ
    rw [hshift]; push_cast; ring
  have h := hp.int_mul_eq n
  simp only [mul_one,Complex.ofReal_intCast,Complex.ofReal_zero,zero_mul,sub_zero] at h
  linear_combination h

theorem real_lift_covers_line (κ : ℝ→ℂ) (hc : Continuous κ) {a b τ : ℂ}
    (hτ : τ≠0) (hfix : ∀ t, a*conj (κ t)+b=κ t)
    (hshift : ∀ t, κ (t+1)=κ t+τ) (x:ℝ) :
    ∃ t, κ t=κ 0+(x:ℂ)*τ := by
  have h1 : κ 1-κ 0=τ := by have H := hshift 0; simp only [zero_add] at H; linear_combination H
  have hreal (z:ℝ) : a*conj (κ z-κ 0)=κ z-κ 0 := by
    rw [map_sub,mul_sub]; linear_combination hfix z - hfix 0
  have hden : a*conj τ=τ := h1 ▸ hreal 1
  have ha : a≠0 := by rintro rfl; exact hτ (by simpa only [zero_mul] using hden.symm)
  let t (r:ℝ) := (κ r-κ 0)/τ
  have him (r:ℝ) : (t r).im=0 := by
    apply Complex.conj_eq_iff_im.mp
    change conj ((κ r-κ 0)/τ)=(κ r-κ 0)/τ
    rw [map_div₀]
    calc
      _ = (a*conj (κ r-κ 0))/(a*conj τ) := (mul_div_mul_left _ _ ha).symm
      _ = _ := by rw [hreal r,hden]
  let v (r:ℝ) := (t r).re
  have hv : Continuous v := continuous_re.comp ((hc.sub continuous_const).div_const _)
  have he (n:ℤ) : v (n:ℝ)=(n:ℝ) := by
    simp [v,t,lifted_period_integer_values κ hshift n,hτ]
  let n := ⌊x⌋
  have hN : x ∈ Icc (v (n:ℝ)) (v ((n+1:ℤ):ℝ)) := by
    rw [he,he,Int.cast_add,Int.cast_one]
    exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show (n:ℝ)≤((n+1:ℤ):ℝ) by rw [Int.cast_add,Int.cast_one]; linarith)
    hv.continuousOn hN
  have eq : t r=(x:ℂ) := Complex.ext hr (by simpa using him r)
  have H := (div_eq_iff hτ).mp eq
  exact ⟨r,by change κ r-κ 0=(x:ℂ)*τ at H; linear_combination H⟩

theorem collinear_deck_periods {X : Type*} (π₀ : ℂ→X)
    (K : AddCircle (1:ℝ)→X) (hi : Injective K) (κ : ℝ→ℂ) (hc : Continuous κ)
    (hp : ∀ t:ℝ, π₀ (κ t)=K t) {a b τ : ℂ}
    (hfix : ∀ t, a*conj (κ t)+b=κ t) (hshift : ∀ t, κ (t+1)=κ t+τ)
    (σ:ℂ) (hparallel : ∃ t : ℝ, σ=(t:ℂ)*τ) (hdeck : π₀ (κ 0+σ)=π₀ (κ 0)) :
    ∃ k : ℤ, σ=(k:ℂ)*τ := by
  have hτ := real_lift_monodromy_ne π₀ K hi κ hc hp hfix hshift
  obtain ⟨v,hv⟩ := hparallel
  obtain ⟨r,hr⟩ := real_lift_covers_line κ hc hτ hfix hshift v
  rw [← hv] at hr
  have hco : (r : AddCircle (1:ℝ))=0 := by
    apply hi
    calc
      K (r : AddCircle (1:ℝ)) = π₀ (κ r) := (hp r).symm
      _ = π₀ (κ 0+σ) := congrArg π₀ hr
      _ = π₀ (κ 0) := hdeck
      _ = K 0 := hp 0
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hco
  have hkr : (k:ℝ)=r := by simpa only [zsmul_eq_mul,mul_one] using hk
  have H := lifted_period_integer_values κ hshift k
  rw [hkr,hr] at H
  exact ⟨k,add_left_cancel H⟩

#print axioms real_lift_monodromy_ne
#print axioms collinear_deck_periods
end KiwiLean.R405.ParabolicCertificate



/-! # Lifts on a parabolic cover with two nonparallel deck translations
A lift translates by a constant vector on each deck translation. Differentiating
makes its derivative genuinely doubly periodic, hence bounded on a compact
parallelogram and constant by Liouville. No surface-classification or explicit
elliptic-function theorem is used. -/
namespace KiwiLean.R405.ParabolicCertificate
open Set Filter Function Topology Complex Metric

theorem real_span_two_periods {τ σ : ℂ} (hτ : τ≠0) (hσ : (σ/τ).im≠0) (z:ℂ) :
    ∃ a b : ℝ, z=(a:ℂ)*τ+(b:ℂ)*σ := by
  let c := σ/τ
  let w := z/τ
  let b := w.im/c.im
  let a := w.re-b*c.re
  have hc : c.im≠0 := hσ
  have he : (a:ℂ)+(b:ℂ)*c=w := by
    apply Complex.ext
    · simp [a,Complex.mul_re]
    · simp [b,Complex.mul_im,hc]
  refine ⟨a,b,?_⟩
  have H := congrArg (·*τ) he
  simpa only [add_mul,mul_assoc,show w*τ=z from div_mul_cancel₀ _ hτ,
    show c*τ=σ from div_mul_cancel₀ _ hτ] using H.symm

theorem double_period_compact_image {T : ℂ→ℂ} (hc : Continuous T) {τ σ : ℂ}
    (hτ : τ≠0) (hσ : (σ/τ).im≠0) (p : Periodic T τ) (q : Periodic T σ) :
    Bornology.IsBounded (range T) := by
  let U (v : ℝ × ℝ) : ℂ := T ((v.1:ℂ)*τ + (v.2:ℂ)*σ)
  have hcU : Continuous U := by dsimp [U]; fun_prop
  have hK := (((isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))).image hcU).isBounded
  apply hK.subset
  rintro _ ⟨z,rfl⟩
  obtain ⟨a,b,hz⟩ := real_span_two_periods hτ hσ z
  refine ⟨(Int.fract a,Int.fract b),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩,?_⟩
  have ha : ((Int.fract a:ℝ):ℂ)+(⌊a⌋:ℂ)=(a:ℂ) := by exact_mod_cast Int.fract_add_floor a
  have hb : ((Int.fract b:ℝ):ℂ)+(⌊b⌋:ℂ)=(b:ℂ) := by exact_mod_cast Int.fract_add_floor b
  rw [hz,← ha,← hb]
  change T (((Int.fract a:ℝ):ℂ)*τ+((Int.fract b:ℝ):ℂ)*σ)=_
  rw [show (((Int.fract a:ℝ):ℂ)+(⌊a⌋:ℂ))*τ+(((Int.fract b:ℝ):ℂ)+(⌊b⌋:ℂ))*σ =
      (((Int.fract a:ℝ):ℂ)*τ+((Int.fract b:ℝ):ℂ)*σ+(⌊a⌋:ℂ)*τ)+(⌊b⌋:ℂ)*σ by ring,
    q.int_mul ⌊b⌋,p.int_mul ⌊a⌋]

theorem whole_two_period_lift_affine {F : ℂ→ℂ} (hF : Differentiable ℂ F)
    {τ σ t s : ℂ} (hτ : τ≠0) (hσ : (σ/τ).im≠0)
    (ht : ∀ z, F (z+τ)=F z+t) (hs : ∀ z, F (z+σ)=F z+s) :
    ∀ z, F z=(t/τ)*z+F 0 := by
  have hderiv : Differentiable ℂ (deriv F) := fun z => (hF.analyticAt z).deriv.differentiableAt
  have hper (d e:ℂ) (h : ∀ z, F (z+d)=F z+e) : Periodic (deriv F) d := by
    intro z
    have H := congrArg (fun u:ℂ→ℂ => deriv u z) (funext h)
    simpa only [deriv_comp_add_const,deriv_add_const] using H
  obtain ⟨A,hA⟩ := hderiv.exists_const_forall_eq_of_bounded
    (double_period_compact_image hderiv.continuous hτ hσ (hper τ t ht) (hper σ s hs))
  have hd : Differentiable ℂ (fun z => F z-A*z) := hF.sub (differentiable_id.const_mul A)
  have hconst (z:ℂ) : F z=A*z+F 0 := by
    have H := is_const_of_deriv_eq_zero hd (fun v => by
      rw [deriv_fun_sub (hF v) (show DifferentiableAt ℂ (fun z:ℂ => A*z) v from differentiableAt_id.const_mul A),deriv_const_mul_id,hA,sub_self]) z 0
    simpa only [mul_zero,sub_zero,sub_eq_iff_eq_add,add_comm] using H
  have hAτ : A*τ=t := by
    have H := ht 0
    rw [zero_add,hconst τ] at H
    linear_combination H
  have hratio : A=t/τ := (eq_div_iff hτ).mpr hAτ
  intro z
  exact hratio ▸ hconst z

#print axioms double_period_compact_image
#print axioms whole_two_period_lift_affine
end KiwiLean.R405.ParabolicCertificate



/-! # On the plane covering, deck correction gives normality on all windows
One translation is chosen at the marked basepoint for each map. Exactly the
same translation preserves the projected map everywhere on the plane. Bounded
linear parts and a compact set of basepoint representatives then give local
uniform convergence on the entire lifted plane simultaneously. -/
namespace KiwiLean.R405.ParabolicCertificate
open Set Filter Function Topology Metric

theorem projected_translated_affine_family {X Y I : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] (π : ℂ → X) (hπ : IsOpenMap π) (hs : Surjective π)
    (periods : ∀ z w : ℂ, π z=π w → ∀ u, π (u+w-z)=π u)
    (e : X → Y) (he : Continuous (e ∘ π)) {K:Set X} (hK:IsCompact K)
    (a b : I → ℂ) (z₀:ℂ) (M:ℝ) (ha : ∀ i, ‖a i‖≤M)
    (hpin : ∀ i, π (a i*z₀+b i)∈K) (seq : ℕ → I) :
    ∃ c d : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun n z => e (π (a (seq (φ n))*z+b (seq (φ n)))))
        (fun z => e (π (c*(z-z₀)+d))) atTop := by
  obtain ⟨L,hL,hcov⟩ := compact_representatives_of_open π hπ hs hK
  choose v hv heq using fun n => hcov (hpin (seq n))
  have hlit (n:ℕ) (z:ℂ) : π (a (seq n)*(z-z₀)+v n)=π (a (seq n)*z+b (seq n)) := by
    have H := periods (a (seq n)*z₀+b (seq n)) (v n) (heq n).symm (a (seq n)*z+b (seq n))
    convert H using 2; ring
  obtain ⟨w,_,φ,hφ,hp⟩ := ((isCompact_closedBall (0:ℂ) M).prod hL).tendsto_subseq
    (x:=fun n => (a (seq n),v n)) (fun n => ⟨mem_closedBall_zero_iff.mpr (ha _),hv _⟩)
  have hc : Tendsto (fun n => a (seq (φ n))) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hp
  have hd : Tendsto (fun n => v (φ n)) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hp
  refine ⟨w.1,w.2,φ,hφ,tendstoLocallyUniformly_iff_forall_tendsto.mpr fun z => ?_⟩
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have H0 : Tendsto (fun p : ℕ × ℂ => w.1*(p.2-z₀)+w.2) l (𝓝 (w.1*(z-z₀)+w.2)) :=
    (tendsto_const_nhds.mul (tendsto_snd.sub_const z₀)).add tendsto_const_nhds
  have H1 : Tendsto (fun p : ℕ × ℂ => a (seq (φ p.1))*(p.2-z₀)+v (φ p.1)) l (𝓝 (w.1*(z-z₀)+w.2)) :=
    ((hc.comp tendsto_fst).mul (tendsto_snd.sub_const z₀)).add (hd.comp tendsto_fst)
  have HP0 := (he.tendsto _).comp H0
  have HP1 := (he.tendsto _).comp H1
  have HH := (HP0.prodMk_nhds HP1).mono_right (nhds_le_uniformity _)
  simpa only [Function.comp_apply,hlit] using HH

#print axioms projected_translated_affine_family
end KiwiLean.R405.ParabolicCertificate



/-! # The joint coordinate map has no nontrivial open common right factor
The points of the forward surface are *the actual filters* of pointed image
germs, not merely ambient coordinate values. If the two coordinates both
factor through an open holomorphic map, equal factor values force equality of
the original points, even at ramification. This removes any generic-point or
global normalization assumption in applying common-factor primitivity to the
spherical branch. -/
namespace KiwiLean.R405.ParabolicCertificate
open Set Filter Function Topology

theorem germ_surface_joint_factor_injective {U Y Z : Type*} [TopologicalSpace U]
    [TopologicalSpace Z] (P : ℕ → U → Y)
    (hq : IsOpenMap (Quotient.mk (Setoid.ker (fun w : Σ _ : ℕ, U => Filter.map (stageTrace P) (𝓝 w)))))
    (H : StageSurface P → Z) (B : Z → Y) (hc : Continuous H) (ho : IsOpenMap H)
    (hfactor : ∀ n z, P n z=B (H (stagePoint P n z))) :
    Injective H := by
  let : Setoid (Σ _ : ℕ,U) := Setoid.ker (fun w : Σ _ : ℕ,U => Filter.map (stageTrace P) (𝓝 w))
  let q : (Σ _ : ℕ,U) → StageSurface P := Quotient.mk _
  have hqc : Continuous q := continuous_quotient_mk'
  have hO : IsOpenMap q := hq
  have eq (w : Σ _ : ℕ,U) :
      Filter.map (stageTrace P) (𝓝 w)=Filter.map B (𝓝 (H (q w))) := by
    have H' : stageTrace P=B ∘ H ∘ q := funext fun v => hfactor v.1 v.2
    rw [H',← Filter.map_map,← Filter.map_map,hO.map_nhds_eq hqc.continuousAt,
      ho.map_nhds_eq hc.continuousAt]
  intro x y he
  induction x using Quotient.inductionOn' with
  | _ u =>
    induction y using Quotient.inductionOn' with
    | _ v =>
      apply Quotient.sound
      change Filter.map (stageTrace P) (𝓝 u)=Filter.map (stageTrace P) (𝓝 v)
      rw [eq u,eq v,show H (q u)=H (q v) from he]

#print axioms germ_surface_joint_factor_injective
end KiwiLean.R405.ParabolicCertificate
