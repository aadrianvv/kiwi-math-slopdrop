import KiwiLean.R007.ExactMarkedTwoWing
/-! An arbitrary terminal width, including odd widths, contains the
full even prefix and the rest of the original unconditioned sample.
Each leftover marked characteristic has modulus at most one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology
theorem one_marked_product {w:ℕ}(b n:ℕ)(p:Fin w→unitInterval)(f:Fin w→ℝ)(θ:ℝ):
    ‖mixedIntegrand (blockLaw p) (blockCharge b) (fun z=>phase (centeredStatistic p f z)) n θ‖=
      ∏i,‖geoCF (p i) (f i+θ*((b:ℝ)+i.val))‖:=by
  rw [centered_charge_link,norm_mul,norm_phase,one_mul]
  have H:=weighted_centered_characteristic p (fun i=>f i+θ*((b:ℝ)+i.val)) 1
  simp only [one_mul] at H;rw [H,Complex.norm_prod]

theorem prefix_contraction {u v:ℕ}(b n:ℕ)(p:Fin (u+v)→unitInterval)(f:Fin (u+v)→ℝ)(θ:ℝ):
    ‖mixedIntegrand (blockLaw p) (blockCharge b) (fun z=>phase (centeredStatistic p f z)) n θ‖≤
      ‖mixedIntegrand (blockLaw (fun i:Fin u=>p (Fin.castAdd v i))) (blockCharge b)
       (fun z=>phase (centeredStatistic (fun i:Fin u=>p (Fin.castAdd v i)) (fun i=>f (Fin.castAdd v i)) z)) n θ‖:=by
  rw [one_marked_product,one_marked_product,Fin.prod_univ_add]
  apply mul_le_of_le_one_right (Finset.prod_nonneg fun _ _=>norm_nonneg _)
  exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>geoCF_norm ..)

theorem whole_width_marked_upper {w N:ℕ}(fit:2*N≤w)(b n:ℕ)(np:1≤N)(p:Fin w→unitInterval)
    (hp:∀i,p i≠0){ρ C:ℝ}(rp:0≤ρ)(floor:∀i,ρ≤1-(p i:ℝ))(f g:Fin w→ℝ)
    (cost:(∑i,f i^2)≤C)(θ:ℝ)(ny:|θ|≤Real.pi):
    ‖mixedIntegrand ((blockLaw p).prod (blockLaw p)) (combinedArea b) (combinedMark p f g) n θ‖
      ≤exp ((ρ/8)*C)*exp (-(ρ/64)*(N:ℝ)*min 1 (((N:ℝ)*|θ|/2)^2)):=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le fit
  let q:=fun i:Fin (2*N)=>p (Fin.castAdd v i)
  let a:=fun i:Fin (2*N)=>f (Fin.castAdd v i)
  have shr: (∑i,a i^2)≤C:=by
    rw [Fin.sum_univ_add] at cost
    have H:0≤∑i:Fin v, f (Fin.natAdd (2*N) i)^2:=sum_nonneg (fun _ _=>sq_nonneg _)
    change (∑i:Fin (2*N),f (Fin.castAdd v i)^2)≤C;linarith only[cost,H]
  have K:=product_lattice_integrand (blockLaw p) (blockLaw p) (blockCharge b) (blockCharge b)
    (fun z=>phase (centeredStatistic p f z)) (fun z=>phase (centeredStatistic p g z)) n 0 θ
  have E:combinedMark p f g=fun z=>phase (centeredStatistic p f z.1)*phase (centeredStatistic p g z.2):=funext fun z=>phase_plus _ _
  rw[Nat.add_zero] at K;unfold combinedArea;rw[E,K,norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (mix_mark_bound (blockLaw p) (blockCharge b)
    (fun z=>phase (centeredStatistic p g z)) 0 1 (fun _=>(norm_phase _).le) θ)).trans
  apply (prefix_contraction (u:=2*N) (v:=v) b n p f θ).trans
  apply (actual_marked_envelope N b n np q (fun i=>hp _) rp (fun i=>floor _) a θ ny).trans
  rw [←exp_add];apply exp_le_exp.mpr
  nlinarith only[mul_le_mul_of_nonneg_left shr rp]

#print axioms whole_width_marked_upper
end KiwiLean.R007.BlockFourier.MacroBridge
