import KiwiLean.R411.KernelSaturation

/-! # Saturation through the first gap of the dual kernel

Continuous induction propagates the local slope identity. A kernel
zero with no open gap immediately to its right is harmless, since the
identity holds on a punctured right neighborhood and extends by
continuity of the top jet.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

variable {F A : ℝ → ℝ} {n : ℕ} {L p q b u s x y l : ℝ} {μ : StrongDual ℝ (Values L)}

theorem propagate (hc : Continuous A) (hxy : x ≤ y)
    (h : ∀ p ∈ Ico x y, ∃ t ∈ Ioc p y, A t = A p) : A y = A x := by
  let S := {t | A t = A x}
  have hh : IsClosed (S ∩ Icc x y) :=
    (isClosed_eq hc continuous_const).inter isClosed_Icc
  apply hh.mem_of_ge_of_forall_exists_gt (show x ∈ S from rfl) hxy
  intro t ht
  obtain ⟨z,hz,he⟩ := h t ht.2
  exact ⟨z,he.trans ht.1,hz⟩

theorem full_saturation (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hn : 2 ≤ n) (hb : 0 ≤ b) (hx : b ≤ x) (hy : y ≤ L) (hxy : x ≤ y)
    (hs : |s| = 1) (hk : ∀ t ∈ Ioo x y, 0 ≤ s*kernel n μ t)
    (hz : ∀ t ∈ Ico x y, ∃ v > t, ∀ w ∈ Ioo t v, kernel n μ w ≠ 0) :
    excess (iteratedDeriv (n-1) F) s (sigma n) y =
      excess (iteratedDeriv (n-1) F) s (sigma n) x := by
  let A := excess (iteratedDeriv (n-1) F) s (sigma n)
  have hc : Continuous A := (continuous_const.mul continuous_id).add (continuous_const.mul
    ((contDiff_nat_iff_iteratedDeriv.mp hf.1.1).1 _ le_rfl))
  apply propagate hc hxy
  intro t ht
  obtain ⟨v,hv,hu⟩ := hz t ht
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hv ht.2)
  have hv' := (lt_min_iff.mp hz').1
  have hy' := (lt_min_iff.mp hz').2
  refine ⟨z,⟨hz,hy'.le⟩,?_⟩
  have he : EqOn A (fun _ => A z) (Ioo t z) := by
    intro w hw
    apply Eq.symm
    apply propagate hc hw.2.le
    intro a ha
    have ht' := hw.1.trans_le ha.1
    have hk' : 0 < s*kernel n μ a := by
      refine lt_of_le_of_ne (hk a ⟨ht.1.trans_lt ht',ha.2.trans hy'⟩) ?_
      exact (mul_ne_zero (abs_pos.mp (by rw [hs]; norm_num))
        (hu a ⟨ht',ha.2.trans hv'⟩)).symm
    obtain ⟨r,hr,hg⟩ := local_saturation h hf hn hb (hx.trans (ht.1.trans ht'.le)) hs hk'
    obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hr ha.2)
    have h₁ := (lt_min_iff.mp hc').1
    have h₂ := (lt_min_iff.mp hc').2
    exact ⟨c,⟨hc,h₂.le⟩,hg c ⟨hc.le,h₁⟩ (h₂.le.trans (hy'.le.trans hy))⟩
  have hh := he.closure hc continuous_const
  rw [closure_Ioo hz.ne] at hh
  exact (hh (left_mem_Icc.mpr hz.le)).symm

theorem saturated_contacts_of_radius (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hn : 2 ≤ n)
    (hradius : (n:ℝ)*(2*b)^(n-1) < 1) (hb : b ∈ Ioc (0:ℝ) (7/15)) (hL : 2 ≤ L) :
    ∃ (l : ℝ) (m : ℕ), l ∈ Icc b L ∧ Contacts F l ((-1:ℝ)^(n-1)) (n+m) ∧
      ∃ J : ℝ → ℕ, MonotoneOn J (Icc b l) ∧ (∀ t ∈ Icc b l, J t ≤ m) ∧
      ∀ x ∈ Icc b l, ∀ y ∈ Icc b l, x ≤ y → J x = J y →
        (-1:ℝ)^(J x)*(iteratedDeriv (n-1) F y - iteratedDeriv (n-1) F x) =
          -(sigma n*(y-x)) := by
  have hn' : 2 ≤ n := by omega
  have hh := kernel_limited (by linarith) h hf hn'
  obtain ⟨l,hl,hr,hz⟩ := hh.gap (b := b) (kernel_continuous μ n) (by linarith [hb.2])
    (fun _ ht => kernel_right hn' μ ht)
  obtain ⟨J,hJ,hk,hs⟩ := hh.partition (fun _ ht => kernel_pos_of_radius hn hradius hL hb h hf ht) hl
  refine ⟨l,J l,hl,kernel_contacts h hf hn' (hb.1.le.trans hl.1) hr hk,
    J,hJ,fun t ht => hJ ht (right_mem_Icc.mpr hl.1) ht.2,?_⟩
  intro x hx y hy hxy he
  have ht := full_saturation h hf hn' hb.1.le hx.1 (hy.2.trans hl.2) hxy
    (by simp : |(-1:ℝ)^(J x)| = 1) (hs x hx y hy he)
    (fun t h => hz t ⟨hx.1.trans h.1,h.2.trans_le hy.2⟩)
  unfold excess at ht
  linarith only [ht]

theorem saturated_contacts (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hn : 100 ≤ n) (hb : b ∈ Ioc (0:ℝ) (7/15)) (hL : 2 ≤ L) :
    ∃ (l : ℝ) (m : ℕ), l ∈ Icc b L ∧ Contacts F l ((-1:ℝ)^(n-1)) (n+m) ∧
      ∃ J : ℝ → ℕ, MonotoneOn J (Icc b l) ∧ (∀ t ∈ Icc b l, J t ≤ m) ∧
      ∀ x ∈ Icc b l, ∀ y ∈ Icc b l, x ≤ y → J x = J y →
        (-1:ℝ)^(J x)*(iteratedDeriv (n-1) F y - iteratedDeriv (n-1) F x) =
          -(sigma n*(y-x)) :=
  saturated_contacts_of_radius h hf (by omega) (radius_test hn hb) hb hL

#print axioms saturated_contacts
end KiwiLean.R411.Collar
