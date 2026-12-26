import KiwiLean.R404.Dec26CommonBank
import KiwiLean.R404.TriangularReservoirArmMoments
import Mathlib.MeasureTheory.Measure.Real

/-! Any finite Boolean pattern on different subintervals of one wall, all
containing a marked physical coordinate, is determined by ordinary single
interval hit probabilities against ONE common probe. No joint-stability
axiom, continuum coupling or independence assumption is needed. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open Set MeasureTheory Filter
open scoped Topology Classical
noncomputable section

variable {ι : Type*} (V P : ℕ → Set Site) (N : ℕ → ℕ)

theorem bank_measurable (u v : ℤ) (n : ℕ) : MeasurableSet (bankEvent V P N u v n) := by
  let T := westPort (N n) (u*(n:ℤ)+1) (v*(n:ℤ))
  have eq : bankEvent V P N u v n = ⋃ x : P n, ⋃ y : T, {ω | Walk (openSites ω ∩ V n) x y} := by
    ext ω
    simp only [bankEvent,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,h⟩ => ⟨⟨x,hx⟩,⟨y,hy⟩,h⟩,fun ⟨x,y,h⟩ => ⟨x.val,x.2,y.val,y.2,h⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion; intro x
  apply MeasurableSet.iUnion; intro y
  apply measurableSet_walk
  intro z
  by_cases h : z ∈ V n
  · have e := (measurableSet_singleton true).preimage
        (measurable_pi_apply z : Measurable (fun ω : Config => ω z))
    convert e using 1
    ext ω
    simp [openSites,h]
  simp only [mem_inter_iff,h,and_false,Set.ofPred_false,MeasurableSet.empty]

def bankPattern (u v : ι → ℤ) (yes no : Finset ι) (n : ℕ) : Set Config :=
  {ω | (∀ i ∈ yes,ω ∈ bankEvent V P N (u i) (v i) n) ∧
        ∀ i ∈ no,ω ∉ bankEvent V P N (u i) (v i) n}

theorem patterns_from_single_banks (μ : Measure Config) [IsProbabilityMeasure μ]
    (b : ℤ) (u v : ι → ℤ) (mid : ∀ i, u i ≤ b ∧ b ≤ v i)
    (long : ∀ i, u i < v i)
    (single : ∀ i j, u i < v j → ∃ L : ℝ, Tendsto (fun n => μ.real (bankEvent V P N (u i) (v j) n)) atTop (𝓝 L))
    (yes no : Finset ι) :
    ∃ L : ℝ, Tendsto (fun n => μ.real (bankPattern V P N u v yes no n)) atTop (𝓝 L) := by
  classical
  induction yes using Finset.induction_on generalizing no with
  | empty =>
    by_cases ne : no.Nonempty
    · obtain ⟨i,hi,j,_,bounds,hull⟩ := finite_bank_hull no ne u v b (fun t _ => mid t) V P N
      obtain ⟨L,lim⟩ := single i j ((long i).trans_le (bounds i hi).2)
      refine ⟨1-L,(lim.const_sub 1).congr ?_⟩
      intro n
      have eq : bankPattern V P N u v ∅ no n = (bankEvent V P N (u i) (v j) n)ᶜ := by
        rw [←hull n]
        ext ω
        simp [bankPattern]
      rw [eq,probReal_compl_eq_one_sub (bank_measurable V P N _ _ n)]
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    have eq (n) : bankPattern V P N u v ∅ ∅ n=univ := by ext; simp [bankPattern]
    simp only [eq]
    exact ⟨_,tendsto_const_nhds⟩
  | @insert i F _ ih =>
    obtain ⟨A,a⟩ := ih no
    obtain ⟨B,h⟩ := ih (insert i no)
    refine ⟨A-B,(a.sub h).congr ?_⟩
    intro n
    let W := bankPattern V P N u v F no n
    let E := bankEvent V P N (u i) (v i) n
    have left : bankPattern V P N u v (insert i F) no n = W ∩ E := by
      ext ω
      simp only [W,E,bankPattern,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
    have right : bankPattern V P N u v F (insert i no) n = W \ E := by
      ext ω
      simp only [W,E,bankPattern,mem_ofPred_eq,Set.mem_sdiff,Finset.forall_mem_insert]
      tauto
    have add := measureReal_sdiff_add_inter (μ:=μ) (s:=W) (bank_measurable V P N (u i) (v i) n)
    rw [left,right]
    change μ.real W - μ.real (W \ E) = μ.real (W ∩ E)
    exact sub_eq_of_eq_add (by simpa only [add_comm] using add.symm)

#print axioms bank_measurable
#print axioms patterns_from_single_banks
end
end KiwiLean.R404.Triangular.Drive.ArcRead


