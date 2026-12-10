module

public import KiwiLean.AuditC3IID
public import KiwiLean.AuditC3Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
namespace KiwiLean.AuditC3
open MeasureTheory Set SimpleGraph Finset
open scoped unitInterval Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a leaf, success means beating its unique neighbor. -/
theorem chosenByFlags_leaf {v u : V} (hu : G.Adj v u) (hv : G.degree v = 1)
    (b : V → Bool) : chosenByFlags G v b ↔ b u = true := by
  obtain ⟨u',hu',uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  have ident : ∀ z, G.Adj v z → z = u := fun z hz => (uniq _ hz).trans (uniq _ hu).symm
  constructor
  · rintro ⟨c,rfl | h,hwin⟩
    · exact hwin u (.inr hu) hu.ne.symm
    · exact hwin u (.inl (ident c h).symm) hu.ne.symm
  · intro h
    refine ⟨v,.inl rfl,?_⟩
    rintro z (rfl | hz) hne
    · exact (hne rfl).elim
    · simpa [ident z hz] using h

/-- If there are only leaf neighbors then one success among them suffices. -/
theorem chosenByFlags_star {v : V} (hne : (G.neighborFinset v).Nonempty)
    (hl : ∀ w, G.Adj v w → G.degree w = 1) (b : V → Bool) :
    chosenByFlags G v b ↔ ∃ w ∈ G.neighborFinset v, b w = true := by
  constructor
  · rintro ⟨c,rfl | hc,hwin⟩
    · obtain ⟨w,hw⟩ := hne
      have ha := (G.mem_neighborFinset _ _).mp hw
      exact ⟨w,hw,hwin w (.inr ha) ha.ne.symm⟩
    · exact ⟨c,(G.mem_neighborFinset _ _).mpr hc,hwin c (.inl rfl) hc.ne.symm⟩
  · rintro ⟨w,hw,hb⟩
    have ha := (G.mem_neighborFinset _ _).mp hw
    obtain ⟨z,hz,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hl w ha)
    refine ⟨w,.inr ha,?_⟩
    rintro u (rfl | hu) hne'
    · exact hb
    · exact (hne' ((uniq _ hu).trans (uniq _ ha.symm).symm)).elim

private theorem bernoulliProb_eq_cell {A : Type*} [Fintype A] (x : I)
    (E : (A → Bool) → Prop) :
    bernoulliProb (α := A) x E = volume.real {y : A → I | E (lowerFlags x y)} := by
  classical
  rw [lowerFlags_event_volume]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : E b <;> simp [bernoulliWeight,eventValue,h]

theorem bernoulli_any {A : Type*} [Fintype A] (x : I) (s : Finset A) :
    bernoulliProb (x:ℝ) (fun b : A → Bool => ∃ a ∈ s, b a = true) =
      1 - (1-(x:ℝ))^s.card := by
  classical
  rw [bernoulliProb_eq_cell]
  have he : {y : A → I | ∃ a ∈ s, lowerFlags x y a = true} = ((s:Set A).pi (fun _ => Ici x))ᶜ := by
    ext y
    simp [lowerFlags, Set.mem_pi]
  rw [he, probReal_compl_eq_one_sub (MeasurableSet.pi s.countable_toSet (fun _ _ => measurableSet_Ici))]
  congr 1
  change ((Measure.pi (fun _ : A => (volume : Measure I))) _).toReal = _
  simp [Measure.pi_pi_finset, ENNReal.toReal_pow, ENNReal.toReal_ofReal, sub_nonneg.mpr x.2.2]

private theorem interval_any (d : ℕ) :
    (∫ x in (0:ℝ)..1, 1-(1-x)^d) = 1-1/(d+1:ℝ) := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_const) ((by fun_prop : Continuous fun x : ℝ => (1-x)^d).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^d)]
  simp [integral_pow]

theorem chosenProbability_leaf {v : V} (hv : G.degree v = 1) :
    chosenProbability G v = 1/2 := by
  classical
  obtain ⟨u,hu,_⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  rw [chosenProbability_eq_bernoulli]
  calc
    _ = ∫ x in (0:ℝ)..1, 1-(1-x)^1 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have he : chosenByFlags G v = (fun b => ∃ i ∈ ({u} : Finset V), b i = true) := by
        funext b
        apply propext
        simpa using chosenByFlags_leaf G hu hv b
      rw [he]
      simpa using bernoulli_any (⟨x,hx⟩ : I) ({u} : Finset V)
    _ = _ := by rw [interval_any]; norm_num

theorem chosenProbability_star {v : V} (hne : (G.neighborFinset v).Nonempty)
    (hl : ∀ w, G.Adj v w → G.degree w = 1) :
    chosenProbability G v = 1-1/((G.degree v:ℝ)+1) := by
  rw [chosenProbability_eq_bernoulli, ← interval_any]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have he : chosenByFlags G v = (fun b => ∃ i ∈ G.neighborFinset v, b i = true) :=
    funext fun b => propext (chosenByFlags_star G hne hl b)
  rw [he]
  exact bernoulli_any (⟨x,hx⟩ : I) (G.neighborFinset v)

/-- Even a core vertex with no core neighbors has strict budget slack. -/
theorem star_group_strict {v : V} (hv : v ∈ coreVertices G)
    (hc : coreNeighbors G v = ∅) :
    groupMass G (chosenProbability G) v < sharp*((leafNeighbors G v).card+1:ℝ) := by
  have hd := ((mem_coreVertices G).mp hv)
  have hcard := card_coreNeighbors_add_leafNeighbors G v
  rw [hc, Finset.card_empty, zero_add] at hcard
  have hl : ∀ w, G.Adj v w → G.degree w = 1 := by
    intro w hw
    have hp : 0 < G.degree w := Finset.card_pos.mpr ⟨v,(G.mem_neighborFinset _ _).mpr hw.symm⟩
    by_contra h
    have : w ∈ coreNeighbors G v := (mem_coreNeighbors G).mpr ⟨hw,by omega⟩
    simp [hc] at this
  rw [groupMass, chosenProbability_star G (card_pos.mp (by change 0 < G.degree v; omega)) hl,
    hcard]
  have hn : 0 < (G.degree v : ℝ)+1 := by positivity
  calc
    _ ≤ (9/16:ℝ)*((G.degree v:ℝ)+1) := by
      field_simp
      nlinarith [sq_nonneg ((G.degree v:ℝ)-3)]
    _ < _ := by apply mul_lt_mul_of_pos_right _ hn; norm_num [sharp]

theorem expectedDistinct_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hn : Fintype.card V = 2) :
    expectedDistinct G < sharp*(Fintype.card V:ℝ) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd (v : V) : G.degree v = 1 := by
    have hp := hG.preconnected.degree_pos_of_nontrivial v
    have hlt := G.degree_lt_card_verts v
    omega
  rw [expectedDistinct_eq]
  simp only [fun v => chosenProbability_leaf G (hd v), Finset.sum_const,
    Finset.card_univ, hn, Nat.cast_ofNat]
  norm_num [sharp]

#print axioms expectedDistinct_two
#print axioms chosenProbability_leaf
#print axioms star_group_strict
end KiwiLean.AuditC3
