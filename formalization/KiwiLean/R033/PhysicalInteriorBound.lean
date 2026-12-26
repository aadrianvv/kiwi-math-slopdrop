import KiwiLean.R033.InteriorEnvelope
import KiwiLean.R033.InteriorShellPrice
import KiwiLean.R033.TransferScales

/-! Conditional exclusion of roots away from the two compact endpoint
tests. The exponent is allowed arbitrarily close to three from above. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem physical_interior_bound (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {L η ε : ℝ} (lp : 0 ≤ L) (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      (terminalConditional F W L η n).real (physicalInteriorTest F n J)ᶜ ≤ ε := by
  obtain ⟨p,r,_,pp,rp,ru,_,expo,_⟩ := transfer_parameter_range hg (by norm_num : (0:ℝ)<1/3)
  obtain ⟨D,dp,row⟩ := interior_bad_price F ν H W raw ind noise bp I
    (zero_le_one.trans pp.le) rp ru expo (half_pos ep)
  obtain ⟨C,cn,envelope⟩ := interior_envelope F pp dp
  obtain ⟨M,large⟩ := eventually_atTop.1 (interior_power_eventually hp p L)
  obtain ⟨j,price,mj⟩ := ((interior_shell_price F W ind noise pp
    (show 0 ≤ C+1 by positivity) (half_pos ep)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop M)).exists
  filter_upwards [eventually_ge_atTop ((j:ℝ)+1)] with J wide
  filter_upwards [evenQuarter_tendsto.eventually_ge_atTop 2,row] with n wh cost
  intro even
  let h := terminalCut n
  let R := terminalScale n
  let S := Icc (log 2) (log R)
  let f := fun t => L * exp (-η * min (t-log 2) (log R-t))
  let G := physicalWall F h S (f-interiorCut (log 2) (log R) p (C+1) j)
  let Q := terminalConditional F W L η n
  have : IsFiniteMeasure Q := terminal_finite F W L η n
  have ma : Q.real Gᶜ ≤ ε/2 := by
    have ne : S.Nonempty := nonempty_Icc.mpr
      (log_le_log (by norm_num) (show (2:ℝ) ≤ (h:ℝ)+2 by simp))
    have band (t : ℝ) (ht : t ∈ S) : 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2 :=
      ⟨(log_le_iff_le_exp (by norm_num)).mp ht.1,(le_log_iff_exp_le (by positivity)).mp ht.2⟩
    exact price (h:=h) wh S ne band f (by unfold f; fun_prop)
      (fun _ _ => mul_nonneg lp (exp_pos _).le) (log 2) (log R)
  have full : ∀ᵐ z ∂Q, ∀ i : Fin 3, ∀ k, fullPrimitiveMatch F (2^k) (z i k) := by
    have base : ∀ᵐ z ∂(Measure.pi (fun _ : Fin 3 => W)),
        ∀ i : Fin 3, ∀ k, fullPrimitiveMatch F (2^k) (z i k) :=
      ae_all_iff.mpr (fun i =>
        (measurePreserving_eval (fun _ : Fin 3 => W) i).quasiMeasurePreserving.ae good)
    exact base.filter_mono cond_absolutelyContinuous.ae_le
  have sub : (physicalInteriorTest F n J)ᶜ ≤ᵐ[Q] interiorBad F n p D ∪ Gᶜ := by
    filter_upwards [full] with z hz
    intro fail
    by_cases bad : z ∈ interiorBad F n p D
    · exact Or.inl bad
    refine Or.inr fun gz => fail (physicalInteriorTest_of_read ?_)
    intro t ht rev sg
    have inner : t ∈ Icc (log 2 + j + 1) (log R - j - 1) :=
      ⟨by linarith only [ht.1,wide],by unfold R; linarith only [ht.2,wide]⟩
    have st : t ∈ S := ⟨by linarith [inner.1,Nat.cast_nonneg (α:=ℝ) j],
      by linarith [inner.2,Nat.cast_nonneg (α:=ℝ) j]⟩
    have err := envelope wh even z hz bad t st rev sg
    have far := interiorCut_far (p:=p) (C:=C) inner (fun u hu => large u (mj.trans hu))
    have sum := (physicalWall_piece (n:=n) gz st rev sg).trans_lt far
    unfold R at sum
    linarith only [err,sum]
  apply (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae sub)).trans
  exact (measureReal_union_le ..).trans ((add_le_add (cost even lp) ma).trans_eq (add_halves ε))

#print axioms physical_interior_bound
end KiwiLean.R033
