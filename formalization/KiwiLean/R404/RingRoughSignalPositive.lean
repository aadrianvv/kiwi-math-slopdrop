import KiwiLean.R404.RingRoughSignalCauchy

/-! Only intersections in which all the queried paths are required
to occur enter the price hypothesis. Subtraction gives all finite
positive and negative patterns in the common experiment. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped Classical Topology

abbrev Signal := ℕ → Set Config
def common (F : Finset Signal) (k : ℕ) := {ω | ∀ E ∈ F, ω ∈ E k}

def PositivePrices (S : Set Signal) : Prop :=
  ∀ F : Finset Signal, (∀ E ∈ F, E ∈ S) →
    ∃ p : ℝ, Tendsto (fun k => (siteLaw critical).real (common F k)) atTop (𝓝 p)

def answers (E : ℕ → Signal) (k : ℕ) (ω : Config) : Tape := fun n => decide (ω ∈ E n k)

theorem signed_prices {S : Set Signal} (prices : PositivePrices S)
    {E : ℕ → Signal} (mem : ∀ i, E i ∈ S) (meas : ∀ i k, MeasurableSet (E i k))
    (n : ℕ) (u : Tape) (F : Finset Signal) (sub : ∀ A ∈ F, A ∈ S) :
    ∃ p : ℝ, Tendsto (fun k => (siteLaw critical).real
      (common F k ∩ answers E k ⁻¹' word n u)) atTop (𝓝 p) := by
  induction n generalizing F with
  | zero =>
    have eq : word 0 u = univ := by ext; simp [word]
    simpa only [eq,preimage_univ,inter_univ] using prices F sub
  | succ n ih =>
    obtain ⟨v,pay⟩ := ih (insert (E n) F) (by
      intro A h
      rcases Finset.mem_insert.mp h with rfl | old
      · exact mem n
      exact sub A old)
    let W := fun k => common F k ∩ answers E k ⁻¹' word n u
    have e (k) : common (insert (E n) F) k ∩ answers E k ⁻¹' word n u = W k ∩ E n k := by
      ext ω
      simp only [W,common,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
    cases b : u n
    · obtain ⟨r,old⟩ := ih F sub
      refine ⟨r-v,(old.sub pay).congr ?_⟩
      intro k
      have eq : common F k ∩ answers E k ⁻¹' word (n+1) u = W k \ E n k := by
        ext ω
        simp only [W,mem_inter_iff,mem_preimage,word_next,b,answers,decide_eq_false_iff_not,
          Set.mem_sdiff,and_assoc]
      rw [eq,e]
      exact sub_eq_of_eq_add (measureReal_sdiff_add_inter (μ:=siteLaw critical) (s:=W k)
        (meas n k)).symm
    refine ⟨v,pay.congr ?_⟩
    intro k
    rw [e]
    congr 1
    ext ω
    simp only [W,mem_inter_iff,mem_preimage,word_next,b,answers,decide_eq_true_eq,and_assoc]

#print axioms signed_prices
end KiwiLean.R404.GPSRoom.Signals
