import KiwiLean.R033.AsymmetricClip
import KiwiLean.R033.CoreRatePrice
/-! Sharp length-dependent prices for a real Kac block, rather than a
polynomial of unspecified degree. Its two own channels have cost exponent
5(b+ε)/2 each; its two opposite channels cost only (b+ε)/2 each. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology
theorem heterogeneous_kac_price (L:PathLaw stationary):∃β:ℝ,0≤β ∧ HasRate L.samples L.μ β ∧
  ∀ ε:ℝ,0<ε→∃C:ℝ,0<C ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    (S:Set ℝ),S.Nonempty→∀(k:ℝ→ℝ),Continuous k→(∀x∈S,a≤exp x ∧ exp x≤b)→(∀x∈S,0≤k x)→
    ∀(s:ℝ) {D:ℝ},0≤D→∀(terminal:Bool),(terminal=true → ∀x∈S,x≤s) →
    Q.μ.real (below Q.X S (fun t=>k t+D*blockProfile s t)) ≤
      (C*(1+D)^((if terminal then (1/2:ℝ) else 5/2)*(β+ε))) * Q.μ.real (below Q.X S k) :=by
  obtain ⟨β,hβ,rate,J⟩:=core_rate_price L
  refine ⟨β,hβ,rate,?_⟩
  intro ε he
  obtain ⟨C,c0,F⟩:=J ε he
  refine ⟨C,c0,?_⟩;intro a b ha hab Q S ne k ck band hk s D hd terminal right
  let l:=leftCut s D
  let r:=rightCut s D
  let w:ℝ:=if terminal then 1/2 else 5/2
  let T:=w*log (1+D)
  have pos:0<1+D:=by linarith only [hd]
  have no:0≤T:=mul_nonneg (by dsimp only [w];split_ifs <;>norm_num) (log_nonneg (by linarith only [hd]))
  have excl:∀t∈S,t∉Icc l (l+T)→t∉Icc l r:=by
    intro t ht hn hz
    apply hn
    refine ⟨hz.1,?_⟩
    cases terminal
    · have h:=asymmetric_cut_length s D
      dsimp only [l,r] at hz
      dsimp [l,T,w];linarith only [hz.2,h]
    · have h:=right rfl t ht
      dsimp [l,leftCut,T,w];linarith only [h]
  have res:∀t∈S,t∉Icc l (l+T) → D*blockProfile s t≤residualTail l t+residualTail r t:=
    fun t ht hn=>profile_residual hd s t (excl t ht hn)
  have G:=F ha hab Q S ne k ck band hk l T l r no (fun t=>D*blockProfile s t) res
  have E:exp ((β+ε)*T)=(1+D)^(w*(β+ε)):=by rw [rpow_def_of_pos pos];congr 1;unfold T;ring
  rw [E] at G
  exact G
#print axioms heterogeneous_kac_price
end KiwiLean.R033
