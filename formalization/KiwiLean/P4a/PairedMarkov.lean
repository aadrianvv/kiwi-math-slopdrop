import KiwiLean.P4a.CausalMarkov
import KiwiLean.P4a.LampertiReadout

/-! Simultaneous prediction for both slow filters. Independence is
proved for the full future innovation and full past blocks at once. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {Ω ι T : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

def side {A : Type} (x y : A → Driving) := Sum.elim (driveL ∘ x) (driveR ∘ y)

theorem side_gram {A B : Type} {x y : A → Driving} {u v : B → Driving}
    {x' y' : A → Driving} {u' v' : B → Driving}
    (h₁ : ∀ i j, ⟪x i,u j⟫ = ⟪x' i,u' j⟫) (h₂ : ∀ i j, ⟪y i,v j⟫ = ⟪y' i,v' j⟫) :
    ∀ i j, ⟪side x y i,side u v j⟫ = ⟪side x' y' i,side u' v' j⟫ := by
  rintro (i|i) (j|j)
  · exact (driveL.inner_map_map _ _).trans ((h₁ i j).trans (driveL.inner_map_map _ _).symm)
  · exact (drive_orthogonal _ _).trans (drive_orthogonal _ _).symm
  · rw [real_inner_comm,real_inner_comm (side u' v' _)]
    exact (drive_orthogonal _ _).trans (drive_orthogonal _ _).symm
  exact (driveR.inner_map_map _ _).trans ((h₂ i j).trans (driveR.inner_map_map _ _).symm)

theorem side_ortho {A B : Type} {x y : A → Driving} {u v : B → Driving}
    (h₁ : ∀ i j, ⟪x i,u j⟫ = 0) (h₂ : ∀ i j, ⟪y i,v j⟫ = 0) :
    ∀ i j, ⟪side x y i,side u v j⟫ = 0 := by
  rintro (i|i) (j|j)
  · exact (driveL.inner_map_map _ _).trans (h₁ i j)
  · exact drive_orthogonal _ _
  · rw [real_inner_comm]; exact drive_orthogonal _ _
  exact (driveR.inner_map_map _ _).trans (h₂ i j)

def unpack (f : (T × ι ⊕ T × ι) → ℝ) (i : T) :=
  ((fun j ↦ f (.inl (i,j))),fun j ↦ f (.inr (i,j)))

theorem unpack_meas : Measurable (unpack (T := T) (ι := ι)) :=
  Measurable.of_eval fun i ↦
    (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl (i,j) : T × ι ⊕ T × ι)).prodMk
    (Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr (i,j) : T × ι ⊕ T × ι))

theorem paired_stationary (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hh : 1/2 < H) (h₁ : H < 1) : StationaryState (pairedState J hh h₁) P := by
  intro s
  let L := leftModes hh h₁
  let R := rightModes hh h₁
  let u (f : (ℕ ⊕ Unit) → Causal) (x : ℝ × (ℕ ⊕ Unit)) := (f x.2).load x.1
  let v (f : (ℕ ⊕ Unit) → Causal) (x : ℝ × (ℕ ⊕ Unit)) := (f x.2).load (s+x.1)
  have he (f : (ℕ ⊕ Unit) → Causal) (i j : ℝ × (ℕ ⊕ Unit)) :
      ⟪u f i,u f j⟫ = ⟪v f i,v f j⟫ := ((f i.2).load_shift (f j.2) s _ _).symm
  exact (Isonormal.eval_ident hJ (side (u L) (u R)) (side (v L) (v R))
    (side_gram (he L) (he R))).comp unpack_meas

theorem paired_markov (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (hh : 1/2 < H) (h₁ : H < 1) : MarkovState (pairedState J hh h₁) P := by
  intro T _ q hq s
  let L := leftModes hh h₁
  let R := rightModes hh h₁
  obtain ⟨f,hf,he⟩ := (slow_predicts (J.comp driveL) hh h₁ h₀ h₁.le
    (show (0:ℝ) < 1/2 by norm_num)).forecast q hq s
  obtain ⟨g,hg,hg'⟩ := (slow_predicts (J.comp driveR) hh h₁ (sub_pos.mpr h₁)
    (sub_le_self 1 h₀.le) h₀).forecast q hq s
  let x := side (innovation L s q) (innovation R s q)
  let y := side (old L s) (old R s)
  have hi := Isonormal.eval_indep hJ x y (side_ortho (innovation_orthogonal L s q)
    (innovation_orthogonal R s q))
  refine ⟨fun z i ↦ (f z.1 i,g z.2 i),fun ω ↦ unpack (fun i ↦ J (x i) ω),?_,?_,
    hi.comp unpack_meas unpack_meas,?_⟩
  · exact Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp (hf.comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp (hg.comp measurable_snd))
  · exact unpack_meas.comp (Measurable.of_eval fun i ↦ Isonormal.eval_meas J (x i))
  filter_upwards [he,hg'] with ω he' hg''
  exact funext fun i ↦ Prod.ext (congrFun he' i) (congrFun hg'' i)

#print axioms paired_stationary
#print axioms paired_markov
end
end KiwiLean.P4a
