import KiwiLean.R404.Dec24NolinSquareProvider
import KiwiLean.R404.TriangularCylinderHarris
/-! Exact small-scale audit for Nolin's (3.4), with free endpoints.
The 2-by-2 crossing is just its unique interior site's color. Consequently
every used width n≥3 below a positive-threshold characteristic length
automatically excludes both degenerate Bernoulli biases. The accepted
strip theorem need never postulate any positive-probability path at p=0. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Clock RectPivotal

theorem relaxed_square_two : relaxedHorizontal 0 0 2 2 = {ω:Config|ω (1,1)=true} := by
  ext ω
  constructor
  · rintro ⟨l,r,hl,hr,_,_,one|⟨x,y,_,_,w⟩⟩
    · change r.1=0+(2:ℤ) at hr
      have far:r.1-l.1=2:=by omega
      rcases one with ⟨h,_⟩|⟨h,_⟩|⟨_,h⟩
      · rw [far] at h;norm_num at h
      · omega
      · rw [far] at h;norm_num at h
    · have h:=w.1.2
      change 0<x.1 ∧ x.1<0+(2:ℤ) ∧ 0<x.2 ∧ x.2<0+(2:ℤ) at h
      have eq:x=((1,1):Site):=Prod.ext (by omega) (by omega)
      exact eq ▸ w.1.1
  · intro h
    refine ⟨(0,1),(2,1),rfl,by decide,by decide,by decide,Or.inr ⟨(1,1),(1,1),?_,?_,?_⟩⟩
    · exact Or.inl ⟨by decide,rfl⟩
    · exact Or.inl ⟨by decide,rfl⟩
    · exact Walk.refl ⟨h,by change (0:ℤ)<1 ∧ 1<0+2 ∧ 0<1 ∧ 1<0+2;decide⟩

theorem nolin_bias_interior {ε:ℝ}(eh:ε<1/2){p:Bias}{n:ℕ}(big:3≤n)
    (win:embeddedWindow p (nolinLength ε) n) : ε<(p:ℝ) ∧ ε<1-(p:ℝ) := by
  rcases win with critical|len
  · exact ⟨by linarith only [eh,critical],by linarith only [eh,critical]⟩
  have nL:n≤nolinLength ε p:=by exact_mod_cast len
  have hm:ε<(minority p:ℝ):=by
    by_contra! h
    have low:(siteLaw (minority p)).real (relaxedHorizontal 0 0 2 2)≤ε:=by
      rw [relaxed_square_two,open_site_mass];exact h
    have badAtTwo : 2∈{j:ℕ|0<j ∧ (siteLaw (minority p)).real (relaxedHorizontal 0 0 j j)≤ε}:=⟨by decide,low⟩
    have two:nolinLength ε p≤2:=Nat.sInf_le badAtTwo
    omega
  by_cases sub:(p:ℝ)<1/2
  · have h:ε<(p:ℝ):=by simpa only [minority,ite_eq_left sub] using hm
    exact ⟨h,by linarith only [h,sub]⟩
  · have h:ε<1-(p:ℝ):=by simpa only [minority,ite_eq_right sub,unitInterval.coe_symm_eq] using hm
    exact ⟨by linarith only [h,sub],h⟩

/-- Only the biases bounded away from 0 and 1 by the same ε are needed
for the ordinary rectangle comparison in the certified global adapter. -/
theorem PublishedStrips.of_interior_square_word {ε q g η:ℝ}(freeEnds:Bool)
    (ep:0<ε)(eh:ε<1/2)(qp:0<q)(gp:0<g)(hp:0<η)
    (crossing:∀ p:Bias,ε<(p:ℝ)→ ε<1-(p:ℝ)→∀ color:Bool,∀ n:ℕ,3≤n→embeddedWindow p (nolinLength ε) n →
     q≤(siteLaw (if color then p else unitInterval.symm p)).real (relaxedHorizontal (-1) (-1) (803*n) n))
    (product:∀ p:Bias, (p:ℝ)≠1/2 → |(p:ℝ)-1/2|<η →
     g≤|(p:ℝ)-1/2| * (nolinLength ε p:ℝ)^2*
       (siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord freeEnds (nolinLength ε p))) :
    PublishedStrips ε q g η := by
  apply PublishedStrips.of_square_word freeEnds ep eh qp gp hp _ product
  intro p color n hn window
  obtain ⟨l,r⟩:=nolin_bias_interior eh hn window
  exact crossing p l r color n hn window
#print axioms relaxed_square_two
#print axioms nolin_bias_interior
#print axioms PublishedStrips.of_interior_square_word
end KiwiLean.R404.Triangular.OrdinaryArms
