import KiwiLean.Wave10_3ActualRecurrence
import KiwiLean.Wave10_3Recurrence

/-! Wave 10.3: worst-case zero masses over independent entry laws. -/
namespace KiwiLean.Wave10_3Gamma
open Filter Finset KiwiLean.Wave10_3Failure KiwiLean.Wave10_3Projection
  KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3CollisionAverage
  KiwiLean.Wave10_3ActualRecurrence KiwiLean.Wave10_3Recurrence
open scoped Topology

def Capped {V F : Type*} [Fintype F] (η : ℝ) (laws : List (V → F → ℝ)) : Prop :=
  ∀ w ∈ laws, (∀ i x, 0 ≤ w i x) ∧ (∀ i, ∑ x, w i x = 1) ∧ (∀ i x, w i x ≤ η)

theorem capped_projected {V F : Type*} [DecidableEq V] [Fintype F] [CommRing F]
    {η : ℝ} {laws : List (V → F → ℝ)} (h : Capped η laws) (i j : V) :
    Capped η (laws.map (projectedLaw i j)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  have H := projectedLaw_properties i j v η (h v hv).1 (h v hv).2.1 (h v hv).2.2
  exact ⟨fun k x => (H.1 k x).1,H.2,fun k x => (H.1 k x).2⟩

theorem vanishMass_nil {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F] [DecidableEq F] :
    vanishMass ([] : List (V → F → ℝ)) = 0 := by
  classical
  have H : (constantOne : Coeff V F) ≠ 0 := by
    intro h
    have e := congrFun h ∅
    simp [constantOne] at e
  simp [vanishMass,coefficientExpectation,H]

theorem vanishMass_bounds {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F] [DecidableEq F]
    {η : ℝ} {laws : List (V → F → ℝ)} (h : Capped η laws) :
    0 ≤ vanishMass laws ∧ vanishMass laws ≤ 1 := by
  classical
  have hn := fun w hw => (h w hw).1
  have hp := fun w hw => (h w hw).2.1
  constructor
  · rw [← coefficientExpectation_const laws hp 0]
    exact expectation_le_on_homogeneous laws hn hp _ _ (fun g _ => by split <;> norm_num)
  · rw [← coefficientExpectation_const laws hp 1]
    exact expectation_le_on_homogeneous laws hn hp _ _ (fun g _ => by split <;> norm_num)

universe u

/-- Add zero so the supremum is defined even for an impossible cap.
Quantifying over all finite coordinate types avoids reindexing after a
variable is projected out. -/
def feasible (p : ℕ) [Fact p.Prime] (η : ℝ) (n k : ℕ) : Set ℝ :=
  {z | z = 0 ∨ ∃ (V : Type u) (f : Fintype V) (d : DecidableEq V),
    letI := f
    letI := d
    ∃ laws : List (V → ZMod p → ℝ), Fintype.card V = n ∧
      laws.length = n-(k+1) ∧ Capped η laws ∧ z = vanishMass laws}

noncomputable def gamma (p : ℕ) [Fact p.Prime] (η : ℝ) (n k : ℕ) : ℝ :=
  sSup (feasible.{u} p η n k)

theorem gamma_mem_bdd (p : ℕ) [Fact p.Prime] (η : ℝ) (n k : ℕ) :
    BddAbove (feasible.{u} p η n k) := by
  refine ⟨1,fun z hz => ?_⟩
  rcases hz with h | ⟨V,f,d,laws,hn,hm,H,rfl⟩
  · simp [h]
  · let := f
    let := d
    exact (vanishMass_bounds H).2

theorem zero_le_gamma (p : ℕ) [Fact p.Prime] (η : ℝ) (n k : ℕ) : 0 ≤ gamma.{u} p η n k :=
  le_csSup (gamma_mem_bdd.{u} p η n k) (Or.inl rfl)

theorem mass_le_gamma {V : Type u} [Fintype V] [DecidableEq V]
    (p : ℕ) [Fact p.Prime] (η : ℝ) (n k : ℕ)
    (laws : List (V → ZMod p → ℝ)) (hn : Fintype.card V = n)
    (hm : laws.length = n-(k+1)) (h : Capped η laws) :
    vanishMass laws ≤ gamma.{u} p η n k :=
  le_csSup (gamma_mem_bdd.{u} p η n k) (Or.inr ⟨V,inferInstance,inferInstance,laws,hn,hm,h,rfl⟩)

theorem gamma_geometric (p : ℕ) [Fact p.Prime] (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1)
    (n k : ℕ) : gamma.{u} p η n k ≤ η^(k+2)/(1-η) := by
  apply csSup_le (show (feasible.{u} p η n k).Nonempty from ⟨0,Or.inl rfl⟩)
  intro z hz
  have H0 : 0 ≤ η^(k+2)/(1-η) := div_nonneg (pow_nonneg ηn _) (sub_nonneg.mpr η1.le)
  rcases hz with h | ⟨V,f,d,laws,hn,hm,H,rfl⟩
  · simpa only [h] using H0
  · let := f
    let := d
    by_cases h : k+1 ≤ n
    · have R := vanishMass_geometric laws (by omega) η ηn η1
        (fun w hw => (H w hw).1) (fun w hw => (H w hw).2.1) (fun w hw => (H w hw).2.2)
      have E : Fintype.card V-laws.length+1 = k+2 := by omega
      simpa only [E] using R
    · have E : laws = [] := List.length_eq_zero_iff.mp (by omega)
      simpa only [E,vanishMass_nil] using H0

theorem gamma_eventual_recurrence (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : (2:ZMod p) ≠ 0)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1)
    (a : ℝ) (ha : max (2/(p:ℝ)) η < a) (a1 : a < 1)
    (k : ℕ) (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ n in atTop, gamma.{u} p η (n+1) k ≤
      a*gamma.{u} p η n k + (1-a)*gamma.{u} p η (n+1) (k+1) + ε := by
  have E0 : 0 < ε/2 := by linarith
  obtain ⟨N,HN⟩ := row_vanish_recurrence.{u} p h2 η ηn η1 a ha (ε/2) E0
  obtain ⟨B,hB⟩ := exists_nat_gt (a/(ε/2))
  refine eventually_atTop.mpr ⟨max (max N B) (k+2), fun n hn => ?_⟩
  have hnN : N ≤ n+1 := by omega
  have hnB : B ≤ n := by omega
  have hnk : k+2 ≤ n := by omega
  have ag : 0 ≤ a := (ηn.trans (le_max_right _ _)).trans ha.le
  let G := gamma.{u} p η n k
  let G' := gamma.{u} p η (n+1) (k+1)
  have g0 : 0 ≤ G := zero_le_gamma p η n k
  have g0' : 0 ≤ G' := zero_le_gamma p η (n+1) (k+1)
  change gamma.{u} p η (n+1) k ≤ a*G+(1-a)*G'+ε
  apply csSup_le (show (feasible.{u} p η (n+1) k).Nonempty from ⟨0,Or.inl rfl⟩)
  intro z hz
  rcases hz with h | ⟨V,f,d,laws,hc,hl,H,rfl⟩
  · rw [h]; positivity
  · let := f
    let := d
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    cases laws with
    | nil =>
      simp only [List.length_nil] at hl
      omega
    | cons w tail =>
      have hlen : tail.length = (n+1)-(k+1+1) := by
        simp only [List.length_cons] at hl
        omega
      have HT : Capped η tail := fun v hv => H v (List.mem_cons_of_mem _ hv)
      have proj (i j : V) (_ : i ≠ j) : vanishMass (tail.map (projectedLaw i j)) ≤ G := by
        apply mass_le_gamma p η n k _ _ _ (capped_projected HT i j)
        · rw [Fintype.card_subtype_compl]
          simp only [Fintype.card_unique,hc]
          omega
        · rw [List.length_map]; omega
      have R := HN V (by omega) w tail (by omega)
        (fun v hv => (H v hv).1) (fun v hv => (H v hv).2.1) (fun v hv => (H v hv).2.2) G proj
      rw [hc, Nat.add_sub_cancel] at R
      have Htail : vanishMass tail ≤ G' := mass_le_gamma p η (n+1) (k+1) tail hc hlen HT
      have hN0 : (0:ℝ) < (↑(n+1):ℝ) := by positivity
      have Hε : a/(↑(n+1):ℝ) ≤ ε/2 := by
        have Hbn : (B:ℝ) ≤ (↑(n+1):ℝ) := by exact_mod_cast (show B ≤ n+1 by omega)
        have Hb := (div_lt_iff₀ E0).mp hB
        apply (div_le_iff₀ hN0).mpr
        calc
          _ ≤ (B:ℝ)*(ε/2) := Hb.le
          _ ≤ (↑(n+1):ℝ)*(ε/2) := mul_le_mul_of_nonneg_right Hbn E0.le
          _ = _ := mul_comm _ _
      have Hconv : a * (1+(n:ℝ)*G)/(↑(n+1):ℝ) ≤ a*G+a/(↑(n+1):ℝ) := by
        have H : a/(↑(n+1):ℝ)*(↑(n+1):ℝ) = a := div_mul_cancel₀ _ hN0.ne'
        apply (div_le_iff₀ hN0).mpr
        rw [add_mul,H,Nat.cast_add,Nat.cast_one]
        nlinarith [mul_nonneg ag g0]
      linarith [mul_le_mul_of_nonneg_left Htail (sub_nonneg.mpr a1.le)]

theorem gamma_tendsto_zero (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : (2:ZMod p) ≠ 0)
    (hp : 2 < p) (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1) (k : ℕ) :
    Tendsto (fun n => gamma.{u} p η n k) atTop (𝓝 0) := by
  have hp' : (2:ℝ) < p := by exact_mod_cast hp
  have hmax : max (2/(p:ℝ)) η < 1 := max_lt (by
    apply (div_lt_iff₀ (lt_trans (by norm_num) hp')).mpr
    simpa using hp') η1
  obtain ⟨a,ha,a1⟩ := exists_between hmax
  have a0 := (ηn.trans (le_max_right _ _)).trans ha.le
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one ηn η1).comp (tendsto_add_atTop_nat 2)
  have cap : Tendsto (fun k : ℕ => η^(k+2)/(1-η)) atTop (𝓝 0) := by
    simpa using H.div_const (1-η)
  exact affine_recurrence_tendsto_zero_of_eventual (gamma.{u} p η) _ a a0 a1
    (zero_le_gamma.{u} p η) (gamma_geometric.{u} p η ηn η1) cap
    (gamma_eventual_recurrence.{u} p h2 η ηn η1 a ha a1) k

#print axioms gamma_tendsto_zero
#print axioms gamma_geometric
end KiwiLean.Wave10_3Gamma
