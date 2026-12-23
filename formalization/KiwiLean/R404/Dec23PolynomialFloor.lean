import KiwiLean.R404.Dec23IntervalSmoothing

/-! No additive-basis theorem is used. Put the checked list from one
positive interval through the genuine supermultiplicative cluster
bound. The result is a uniform (not sharp) polynomial floor. -/
noncomputable section
open Real Filter
open scoped Topology
namespace KiwiLean.R404.IntervalSmoothing

theorem list_lower {q : ℕ → ℝ} (q0 : ∀j,0≤q j)
    (glue : ∀a b:ℕ,0<a → 0<b → q a*q b≤(b:ℝ)*q (a+b))
    {N : ℕ} (Np : 0<N) {u : ℝ} (up : 0≤u) {l : List ℕ} (has : l≠[])
    (size : l.sum≤N) (each : ∀x∈l,0<x ∧ (N:ℝ)*u≤q x) :
    u^l.length ≤ q l.sum := by
  induction l with
  | nil => exact (has rfl).elim
  | cons x l ih =>
    obtain ⟨xp,xq⟩ := each x List.mem_cons_self
    by_cases empty : l=[]
    · subst l
      simpa only [List.length_cons,List.length_nil,zero_add,pow_one,List.sum_cons,List.sum_nil,add_zero] using
        (le_trans (le_mul_of_one_le_left up (by exact_mod_cast Np : (1:ℝ)≤N)) xq)
    · have forall' := fun k (hk : k∈l) => each k (List.mem_cons_of_mem _ hk)
      have total : x+l.sum≤N := size
      have lq := ih empty (by omega) forall'
      have lp : 0<l.sum := by
        cases l with
        | nil => exact (empty rfl).elim
        | cons h t =>
          have := (forall' h List.mem_cons_self).1
          simp only [List.sum_cons];omega
      have p := glue l.sum x lp xp
      rw [add_comm l.sum x] at p
      have cap : (x:ℝ)*q (x+l.sum)≤(N:ℝ)*q (x+l.sum) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show x≤N by omega)) (q0 _)
      have Npos : 0<(N:ℝ) := by exact_mod_cast Np
      apply (le_of_mul_le_mul_left _ Npos)
      calc (N:ℝ)*u^(x::l).length = u^l.length*((N:ℝ)*u) := by
             simp only [List.length_cons,pow_succ];ring
           _ ≤ q l.sum*q x := mul_le_mul lq xq (mul_nonneg Npos.le up) (q0 _)
           _ ≤ _ := p.trans cap

/-- Uniform in every sufficiently large integer, including ones whose
initial good atom occurs at a smaller location. The resulting exponent
is finite, but no claim about its sharpness is made. -/
theorem eventual_polynomial {q : ℕ → ℝ} (q0 : ∀j,0≤q j)
    (glue : ∀a b:ℕ,0<a → 0<b → q a*q b≤(b:ℝ)*q (a+b))
    {ρ δ C : ℝ} (ρ0:0≤ρ) (δp:0<δ) (C0:0≤C)
    {M : ℕ} (Mp:0<M)
    (block : ∀ᶠ N:ℕ in atTop, ∃a:ℕ, N≤a ∧ a≤M*N ∧ δ*(a:ℝ)^(-ρ)≤q a)
    (smooth : ∀ᶠ j:ℕ in atTop, |q (j+1)-q j|≤C*(j:ℝ)^(-(ρ+1))) :
    ∃ H:ℝ, 0≤H ∧ ∀ᶠ n:ℕ in atTop, (n:ℝ)^(-H)≤q n := by
  let D:ℕ:=⌈2*C/δ⌉₊+1
  have Dp:0<D:=Nat.succ_pos _
  have cost : 2*C≤δ*(D:ℝ) := by
    have d : 2*C/δ≤(D:ℝ) := (Nat.le_ceil _).trans (by dsimp only [D];push_cast;linarith)
    simpa only [mul_comm] using (div_le_iff₀ δp).mp d 
  let T:=4*D*M
  have Tp:0<T:=by dsimp [T];positivity
  obtain ⟨N₀,good⟩:=eventually_atTop.1 block
  obtain ⟨N₁,regular⟩:=eventually_atTop.1 smooth
  let N₂:=max 1 (max N₀ N₁)
  have two₀ : N₀≤N₂ := (le_max_left _ _).trans (le_max_right _ _)
  have two₁ : N₁≤N₂ := (le_max_right _ _).trans (le_max_right _ _)
  have twoP : 1≤N₂ := le_max_left _ _
  let K := 2*T
  let H := (ρ+2)*(K:ℝ)
  refine ⟨H,mul_nonneg (by linarith) (Nat.cast_nonneg _),?_⟩
  filter_upwards [eventually_ge_atTop (2*T*D),eventually_ge_atTop (N₂*T),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ:ℝ))] with n nscale nlarge den
  change 2/δ≤(n:ℝ) at den
  let N:=n/T
  have Ns : N₂≤N := (Nat.le_div_iff_mul_le Tp).2 nlarge
  obtain ⟨a,Na,aM,amass⟩ := good N (two₀.trans Ns)
  obtain ⟨l,has,size,sum,parts⟩ := bounded_allocation Mp Dp nscale Na aM
  have ap : 0<a := (twoP.trans Ns).trans Na
  have ap' : 0<(a:ℝ) := by exact_mod_cast ap
  have nP : 0<n := by nlinarith only [nscale,show 0<2*T*D by positivity]
  have np : 0<(n:ℝ) := by exact_mod_cast nP
  have n1 : (1:ℝ)≤n := by exact_mod_cast nP
  have aN : a≤n := by
    have aa := Nat.mul_le_mul_right N (show M≤T by dsimp [T];nlinarith only [Nat.mul_le_mul_right M Dp])
    have nn := Nat.div_mul_le_self n T
    change a≤M*N at aM
    calc a ≤ M*N := aM
         _ ≤ T*N := aa
         _ ≤ n := by simpa only [N,Nat.mul_comm] using nn
  let u := (n:ℝ)^(-(ρ+2))
  have up : 0≤u := Real.rpow_nonneg np.le _
  have u1 : u≤1 := Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have small : (n:ℝ)⁻¹≤δ/2 := by
    rw [inv_le_iff_one_le_mul₀ np]
    have := (div_le_iff₀ δp).mp den
    nlinarith only [this]
  have gu : (n:ℝ)*u ≤ (δ/2)*(a:ℝ)^(-ρ) := by
    have eq : (n:ℝ)*u = (n:ℝ)⁻¹*(n:ℝ)^(-ρ) := by
      calc (n:ℝ)*u = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(ρ+2)) := by rw [Real.rpow_one]
           _ = (n:ℝ)^(-(1:ℝ))*(n:ℝ)^(-ρ) := by rw [←Real.rpow_add np,←Real.rpow_add np];congr 1;ring
           _ = _ := by rw [Real.rpow_neg_one]
    rw [eq]
    exact mul_le_mul small (Real.rpow_le_rpow_of_nonpos ap' (by exact_mod_cast aN) (by linarith))
      (Real.rpow_nonneg np.le _) (by linarith)
  have all (x : ℕ) (hx:x∈l) : 0<x ∧ (n:ℝ)*u≤q x := by
    obtain ⟨lo,hi⟩:= parts x hx
    refine ⟨ap.trans_le lo,gu.trans ?_⟩
    have d : x-a≤a/D := by omega
    have reg : ∀j≥a,|q (j+1)-q j|≤C*(j:ℝ)^(-(ρ+1)) := fun j ja => regular j ((two₁.trans Ns).trans (Na.trans ja))
    have ans := interval_lower ap Dp ρ0 C0 δp cost amass reg d
    rwa [Nat.add_sub_of_le lo] at ans
  have final := list_lower q0 glue nP up has sum.le all
  rw [sum] at final
  apply le_trans _ final
  calc (n:ℝ)^(-H) = u^K := by
         dsimp only [u,H]
         rw [← Real.rpow_mul_natCast np.le];congr 1;ring
       _ ≤ u^l.length := pow_le_pow_of_le_one up u1 size

#print axioms eventual_polynomial
end KiwiLean.R404.IntervalSmoothing
