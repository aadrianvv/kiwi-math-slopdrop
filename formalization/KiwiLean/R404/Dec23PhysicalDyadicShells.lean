import KiwiLean.R404.Dec23ActualTerminalShell
import KiwiLean.R404.Dec23BoundedRadius
import KiwiLean.R404.TriangularActualShellEq9
import KiwiLean.R404.Dec23ShellVolumePower
/-! Genuine finite-shell plus last (infinite exterior) estimates on the actual Bernoulli lattice. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Classical Real
namespace KiwiLean.R404.Triangular
open RectangleCrossing
/-- Only primal finite-scale Bernoulli arm and spatial crossing tests; no size
probability appears. All bounds stop at the current reference radius. -/
def FisherGeometry (p:ℝ→Icc (0:ℝ) 1) : Prop :=
  ∃ K k c b d₁ d₂ d₃ ε:ℝ,0≤K ∧ 0<k ∧ 0<c ∧ 0<b ∧ b≤1 ∧ 0<d₁ ∧ 0<d₂ ∧ 0<d₃ ∧ 0<ε ∧
  ∀ᶠ R:ℝ in atTop, ε≤(p R:ℝ) ∧ ε≤1-(p R:ℝ) ∧ ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤R→
    FisherPublishedInputs s 80 (p R) K k c b d₁ d₂ d₃

private theorem dyadic4 {k:ℕ} (hk:2≤k):∃s:ℕ,0<s ∧ (2:ℝ)^k=((4*s:ℕ):ℝ):=by
  refine ⟨2^(k-2),by positivity,?_⟩
  have E:k=2+(k-2):=by omega
  calc (2:ℝ)^k=2^(2+(k-2)):=congrArg (fun z:ℕ=>(2:ℝ)^z) E
       _=_:=by push_cast; rw [pow_add]; norm_num

theorem dyadic_lattice_laws_of_fisher (face:SimpleOuterFaceBoundary) (sides:∀s:ℕ,0<s→CrosscutTwoSides s)
    (p:ℝ→Icc (0:ℝ) 1) (geo:FisherGeometry p) (j:ℕ) (D:ℝ) (D0:0≤D) :
    ∃ C U:ℝ,0≤C ∧ 0≤U ∧ ∀ᶠ R:ℝ in atTop,∀N:ℕ,(2:ℝ)^N≤R→R<(2:ℝ)^(N+1)→∀n:ℕ,2≤n→
       (∀k<N,|diff j (shellMass (p R) ((2:ℝ)^k)) n|≤C*((2:ℝ)^k)^(-shellVolumePower j)*
          min 1 ((((2:ℝ)^k)^volumeExponent/(n:ℝ))^D)) ∧
       |diff j (lastShellMass (p R) ((2:ℝ)^N)) n|≤U*((2:ℝ)^N)^(-shellVolumePower j) := by
  obtain ⟨K,kA,c,b,d₁,d₂,d₃,ε,hK,hk,hc,hb,hb1,h₁,h₂,h₃,hε,event⟩:=geo
  obtain ⟨E,_,γ,_,shell⟩:=exists_actual_triangular_shell_eq9_from_published (t₀:=80) (by decide) hK hk hc hε hb hb1 h₁ h₂ h₃ face
  obtain ⟨U,hU,last⟩:=exists_actual_terminal_local_bound (t₀:=80) (by decide) hK hk hc hε hb hb1 h₁ h₂ h₃ face j
  let m:=⌈D*((j+2:ℕ):ℝ)⌉₊+1
  have big:D*((j+2:ℕ):ℝ)≤(m:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _))
  let C₀:=shellConstant j (fourierConstant volumeExponent γ j*E) (fourierConstant volumeExponent γ (j+1)*E) (localShellMomentConstant K m)
  obtain ⟨C₁,hC₁,one⟩:=fixed_small_radius_shell 1 (by norm_num) j D (shellVolumePower j)
  obtain ⟨C₂,_,two⟩:=fixed_small_radius_shell 2 (by norm_num) j D (shellVolumePower j)
  let C:=max C₁ (max C₂ C₀)
  refine ⟨C,U,hC₁.trans (le_max_left _ _),hU,?_⟩
  filter_upwards [event,eventually_ge_atTop (4:ℝ)] with R hR four N floorR next n nbig
  have NN:2≤N:=by
    by_contra! h
    have ep:(2:ℝ)^(N+1)≤2^2:=pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have replace (r V:ℝ) (hV:V≤C) (h:|diff j (shellMass (p R) r) n|≤V*r^(-shellVolumePower j)*min 1 ((r^volumeExponent/(n:ℝ))^D)) (r0:0<r):
      |diff j (shellMass (p R) r) n|≤C*r^(-shellVolumePower j)*min 1 ((r^volumeExponent/(n:ℝ))^D):=by
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV (by positivity)) (le_min zero_le_one (by positivity)))
  constructor
  · intro l less
    by_cases small:l<2
    · interval_cases l
      · rw [pow_zero]
        exact replace 1 C₁ (le_max_left _ _) (one _ _ (by omega)) (by norm_num)
      · rw [pow_one]
        exact replace 2 C₂ ((le_max_left _ _).trans (le_max_right _ _)) (two _ _ (by omega)) (by norm_num)
    · obtain ⟨s,sp,cast⟩:=dyadic4 (le_of_not_gt small)
      have bound:((4*s:ℕ):ℝ)≤R:=cast ▸ (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) less.le).trans floorR
      rw [cast]
      exact replace _ C₀ ((le_max_right _ _).trans (le_max_right _ _))
        (shell sp (sides _ sp) (p R) hR.1 hR.2.1 (hR.2.2 _ sp bound) j m n D (Nat.succ_pos _) (by omega) D0 big) (by positivity)
  · obtain ⟨s,sp,cast⟩:=dyadic4 NN
    rw [cast] at floorR ⊢
    exact last sp (sides _ sp) (p R) hR.1 hR.2.1 (hR.2.2 _ sp floorR) n

#print axioms dyadic_lattice_laws_of_fisher
end KiwiLean.R404.Triangular
