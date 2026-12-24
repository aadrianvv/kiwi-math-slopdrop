import KiwiLean.R404.MixMaintains

/-! # Price of all four mixed-colour attachments -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Five GPSLocal
variable {R Q T m l h N : ℕ} {u v : Fin 4 → Site} {ω ν : Config}
  (P : Span R Q m l h N u v) (A : Base R m h u ω) (B : Crown Q T l h v ω)
open GPSMarks Shore

theorem single_price (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R Q T m l h : ℕ} {u v : Fin 4 → Site} {E F : Set Config} {S : Set Site},
      2 ≤ R → 4*R ≤ Q → 2*Q ≤ T → 3 ≤ h → m ≤ R → m ≤ l → 1200*h < m → Q ≤ R+N*(h/64) →
      ReadsColors (boxAround 0 (R/2)) E → S.Finite → ReadsColors S F →
      (∀ x ∈ S, 2*Q ≤ latticeDist 0 x) →
      (siteLaw half).real ((base R m h u ∩ E) ∩ (crown Q T l h v ∩ F)) * c ≤
        (siteLaw half).real ((frozen 0 0 T ∩ E) ∩ F) := by
  obtain ⟨c,cp,pay⟩ := Trials.pay (N+1)
  refine ⟨c,cp,?_⟩
  intro R Q T m l h u v E F S rp rq qt hp mr ml sep many er fin fr out
  let W := (base R m h u ∩ E) ∩ (crown Q T l h v ∩ F)
  rcases W.eq_empty_or_nonempty with nil|⟨w,⟨⟨A⟩,_⟩,⟨B⟩,_⟩
  · rw [show (base R m h u ∩ E) ∩ (crown Q T l h v ∩ F) = ∅ from nil,
      measureReal_empty,zero_mul];exact measureReal_nonneg
  obtain ⟨P⟩ := span A.P B.P rp rq mr ml sep many
  have read : ReadsColors (boxAround 0 T ∪ S) W := by
    intro x y he
    have eq := he.mono (show boxAround 0 T ⊆ boxAround 0 T ∪ S from subset_union_left)
    exact and_congr (and_congr (base_reads (eq.mono fun _ hx => Nat.le_trans hx (by omega)))
      (er (eq.mono fun _ hx => Nat.le_trans hx (by omega))))
      (and_congr (crown_reads (eq.mono inter_subset_left)) (fr (he.mono subset_union_right)))
  apply pay P.trials hp ((finite_boxAround ..).union fin) read (P.preserve er fr out)
  rintro a ⟨⟨⟨K⟩,left⟩,⟨L⟩,right⟩ ok
  exact ⟨⟨P.join K L rp (by omega) qt hp (P.complete ok),left⟩,right⟩

theorem grid_price (D N : ℕ) (dp : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R Q T m l h r r' n n' s : ℕ} {E F : Set Config} {S : Set Site},
      DomainCharts → Mesh R m r n → Mesh Q l r' n' → 2*s ≤ Q → 4*R ≤ Q → 2*Q ≤ T →
      3 ≤ h → m ≤ l → 1200*h < m → Q ≤ R+N*(h/64) → 2*Q ≤ 160*D*h →
      ReadsColors (boxAround 0 (R/2)) E → S.Finite → ReadsColors S F →
      (∀ x ∈ S, 2*Q ≤ latticeDist 0 x) →
      (siteLaw half).real (((frozen 0 0 (2*R) \ unsafeCut R m r n) ∩ E) ∩
        ((frozen 0 s T \ unsafeCut Q l r' n') ∩ F)) ≤
      C * (siteLaw half).real ((frozen 0 0 T ∩ E) ∩ F) := by
  obtain ⟨c,cp,pay⟩ := single_price N
  refine ⟨((↑((644*D)^4 * (644*D)^4 : ℕ) : ℝ)/c),by positivity,?_⟩
  intro R Q T m l h r r' n n' s E F S charts M L sq rq qt hp ml sep many size er fin fr out
  have rp : 2 ≤ R := by have := M.mp;have := M.mr;have := M.rr;omega
  have mr : m ≤ R := by have := M.mr;have := M.rr;omega
  let I := Fin 4 → ↥(cutGrid R h D)
  let J := Fin 4 → ↥(cutGrid Q h D)
  let A (p : I × J) := (base R m h (fun i => (p.1 i).val) ∩ E) ∩
    (crown Q T l h (fun i => (p.2 i).val) ∩ F)
  have incl : (((frozen 0 0 (2*R) \ unsafeCut R m r n) ∩ E) ∩
      ((frozen 0 s T \ unsafeCut Q l r' n') ∩ F)) ⊆ ⋃ j, A j := by
    rintro w ⟨⟨a,b⟩,x,y⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (base_cover M (by omega : 0 < h) dp (by omega) le_rfl a)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (crown_cover charts L (by omega) dp size sq qt x)
    exact mem_iUnion.mpr ⟨(i,j),⟨hi,b⟩,hj,y⟩
  have card : Fintype.card (I × J) ≤ (644*D)^4 * (644*D)^4 := by
    simp only [I,J,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (cutGrid_card ..) _) (Nat.pow_le_pow_left (cutGrid_card ..) _)
  apply ((measureReal_mono incl).trans (measureReal_iUnion_fintype_le A)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,Finset.sum_mul]
  apply (Finset.sum_le_sum (fun j _ => pay (u:=fun i => (j.1 i).val) (v:=fun i => (j.2 i).val)
    rp rq qt hp mr ml sep many er fin fr out)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) measureReal_nonneg

#print axioms grid_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
