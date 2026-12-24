module

public import KiwiLean.S0689.Lp
public import Mathlib.Analysis.Normed.Group.Quotient

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open scoped ENNReal Topology

def relations (p : ℕ → ℤ) (A : PositiveWeights) : AddSubgroup (Seq A) where
  carrier := {x | ∃ c : ℕ →₀ ℤ, ofFinsupp A c = x ∧ General.weightedSum p c = 0}
  zero_mem' := ⟨0, by simp, by simp [General.weightedSum]⟩
  add_mem' := by
    rintro x y ⟨c, rfl, hc⟩ ⟨d, rfl, hd⟩
    exact ⟨c + d, by simp, by rw [General.weightedSum_add, hc, hd, add_zero]⟩
  neg_mem' := by
    rintro x ⟨c, rfl, hc⟩
    exact ⟨-c, by simp, by rw [General.weightedSum_neg, hc, neg_zero]⟩

theorem mem_relations_iff (p : ℕ → ℤ) (A : PositiveWeights) (x : Seq A) :
    x ∈ relations p A ↔ ∃ c : ℕ →₀ ℤ, ofFinsupp A c = x ∧ General.weightedSum p c = 0 :=
  Iff.rfl

theorem one_div_M_le_dist_of_mem_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ} {x y : Seq A}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ))
    (hx : x ∈ relations p A) (hy : y ∈ relations p A) (hxy : x ≠ y) :
    1 / M ≤ dist x y := by
  rcases hx with ⟨c, rfl, hc⟩
  rcases hy with ⟨d, rfl, hd⟩
  apply one_div_M_le_dist_ofFinsupp_of_relations hp0 hp hM hratio hc hd
  intro hcd
  apply hxy
  rw [hcd]

theorem isClosed_relations
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ)) :
    IsClosed (relations p A : Set (Seq A)) := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro x hx
  by_contra hxL
  have hclose := Metric.mem_closure_iff.mp hx
  obtain ⟨y, hyL, hxy⟩ := hclose (1 / (3 * M)) (by positivity)
  have hyne : y ≠ x := by
    intro h
    subst y
    exact hxL hyL
  have hdistpos : 0 < dist x y := dist_pos.mpr (Ne.symm hyne)
  let η : ℝ := min (1 / (3 * M)) (dist x y / 2)
  have hη : 0 < η := lt_min (by positivity) (half_pos hdistpos)
  obtain ⟨z, hzL, hxz⟩ := hclose η hη
  have hzne : z ≠ y := by
    intro h
    subst z
    have hlt := hxz.trans_le (min_le_right (1 / (3 * M)) (dist x y / 2))
    linarith
  have hbound := one_div_M_le_dist_of_mem_relations hp0 hp hM hratio hyL hzL (Ne.symm hzne)
  have hlt : dist y z < 1 / M := by
    calc
      dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ < 1 / (3 * M) + 1 / (3 * M) := by
        apply add_lt_add
        · rw [dist_comm y x]
          exact hxy
        · exact hxz.trans_le (min_le_left _ _)
      _ < 1 / M := by
        rw [show 1 / (3 * M) + 1 / (3 * M) = 2 / (3 * M) by ring]
        rw [div_lt_div_iff₀ (by positivity : 0 < 3 * M) hM]
        nlinarith
  exact (not_lt_of_ge hbound) hlt

theorem norm_quotient_ofFinsupp (p : ℕ → ℤ) (A : PositiveWeights) (c : ℕ →₀ ℤ) :
    ‖(ofFinsupp A c : Seq A ⧸ relations p A)‖ =
      General.norm p A.coeff (General.weightedSum p c) := by
  rw [QuotientAddGroup.norm_mk, Metric.infDist_eq_iInf, ← sInf_image']
  unfold General.norm
  congr 1
  symm
  ext r
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hmem : ofFinsupp A (c - d) ∈ relations p A := by
      refine ⟨c - d, rfl, ?_⟩
      rw [General.weightedSum_sub, hd, sub_self]
    refine ⟨ofFinsupp A (c - d), hmem, ?_⟩
    rw [dist_ofFinsupp, show c - (c - d) = d by abel]
  · rintro ⟨y, ⟨d, rfl, hd⟩, rfl⟩
    refine ⟨c - d, ?_, ?_⟩
    · rw [General.weightedSum_sub, hd, sub_zero]
    · exact (dist_ofFinsupp A c d).symm

def integerClass (p : ℕ → ℤ) (A : PositiveWeights) (x : ℤ) : Seq A ⧸ relations p A :=
  (ofFinsupp A (Finsupp.single 0 x) : Seq A ⧸ relations p A)

theorem norm_integerClass {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1) (x : ℤ) :
    ‖integerClass p A x‖ = General.norm p A.coeff x := by
  rw [integerClass, norm_quotient_ofFinsupp, General.weightedSum_single_zero hp0]

theorem integerClass_add {p : ℕ → ℤ} {A : PositiveWeights} (x y : ℤ) :
    integerClass p A (x + y) = integerClass p A x + integerClass p A y := by
  have h : Finsupp.single 0 (x + y) =
      Finsupp.single 0 x + Finsupp.single 0 y := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  simp only [integerClass]
  rw [h, ofFinsupp_add, QuotientAddGroup.mk_add]

theorem dist_integerClass {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1) (x y : ℤ) :
    dist (integerClass p A x) (integerClass p A y) = General.norm p A.coeff (x - y) := by
  rw [dist_eq_norm]
  change ‖(ofFinsupp A (Finsupp.single 0 x) : Seq A ⧸ relations p A) -
    (ofFinsupp A (Finsupp.single 0 y) : Seq A ⧸ relations p A)‖ = _
  rw [← QuotientAddGroup.mk_sub, ← ofFinsupp_sub, norm_quotient_ofFinsupp,
    General.weightedSum_sub, General.weightedSum_single_zero hp0,
    General.weightedSum_single_zero hp0]

theorem quotient_ofFinsupp_eq_integerClass {p : ℕ → ℤ} {A : PositiveWeights}
    (hp0 : p 0 = 1) (c : ℕ →₀ ℤ) :
    (ofFinsupp A c : Seq A ⧸ relations p A) =
      integerClass p A (General.weightedSum p c) := by
  rw [integerClass, QuotientAddGroup.eq_iff_sub_mem]
  refine ⟨c - Finsupp.single 0 (General.weightedSum p c), by simp, ?_⟩
  rw [General.weightedSum_sub, General.weightedSum_single_zero hp0, sub_self]

theorem dist_quotient_ofFinsupp {p : ℕ → ℤ} {A : PositiveWeights} (c d : ℕ →₀ ℤ) :
    dist (ofFinsupp A c : Seq A ⧸ relations p A) (ofFinsupp A d : Seq A ⧸ relations p A) =
      General.norm p A.coeff (General.weightedSum p c - General.weightedSum p d) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← ofFinsupp_sub,
    norm_quotient_ofFinsupp, General.weightedSum_sub]

theorem exists_integerClass_dist_lt {p : ℕ → ℤ} {A : PositiveWeights}
    (hp0 : p 0 = 1) (q : Seq A ⧸ relations p A) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℤ, dist (integerClass p A x) q < ε := by
  obtain ⟨m, hm⟩ := Quot.exists_rep q
  obtain ⟨c, hc⟩ := exists_ofFinsupp_dist_lt A m hε
  refine ⟨General.weightedSum p c, ?_⟩
  rw [← quotient_ofFinsupp_eq_integerClass hp0 c, ← hm]
  calc
    dist (ofFinsupp A c : Seq A ⧸ relations p A) (m : Seq A ⧸ relations p A) =
        ‖(ofFinsupp A c : Seq A ⧸ relations p A) - (m : Seq A ⧸ relations p A)‖ :=
      dist_eq_norm _ _
    _ = ‖((ofFinsupp A c - m : Seq A) : Seq A ⧸ relations p A)‖ := by
      rw [QuotientAddGroup.mk_sub]
    _ ≤ ‖ofFinsupp A c - m‖ := QuotientAddGroup.norm_mk_le_norm
    _ = dist (ofFinsupp A c) m := (dist_eq_norm _ _).symm
    _ < ε := hc

theorem denseRange_integerClass {p : ℕ → ℤ} {A : PositiveWeights} (hp0 : p 0 = 1) :
    DenseRange (integerClass p A) := by
  rw [Metric.denseRange_iff]
  intro q ε hε
  obtain ⟨x, hx⟩ := exists_integerClass_dist_lt hp0 q hε
  exact ⟨x, by simpa only [dist_comm] using hx⟩

theorem completeSpace_relations_quotient
    {p : ℕ → ℤ} {A : PositiveWeights} {M : ℝ}
    (hp0 : p 0 = 1) (hp : StrictMono p) (hM : 0 < M)
    (hratio : ∀ j i, j < i → (p j : ℝ) ≤ M * A.coeff j * (p i : ℝ)) :
    CompleteSpace (Seq A ⧸ relations p A) := by
  let _ : IsClosed (relations p A : Set (Seq A)) := isClosed_relations hp0 hp hM hratio
  infer_instance

end

end KiwiLean.S0689.Weighted
