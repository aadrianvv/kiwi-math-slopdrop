import KiwiLean.R033.ReversePhysicalRows

/-! The finite physical split has the exact product law required for
resampling. The untouched portion includes the entire cumulative suffix. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem independent_coordinate_factors {ι : Type} {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {W : Measure (∀ i, Y i)} [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ι) (z : ∀ j, Y j) => z i) W)
    {A B : Set ι} (dis : Disjoint A B)
    {f : (∀ i, Y i) → X} {g : (∀ i, Y i) → Z} (mf : Measurable f) (mg : Measurable g)
    (lf : ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y)
    (lg : ∀ x y, (∀ i ∈ B, x i = y i) → g x = g y) : IndepFun f g W := by
  classical
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure W
  let fill := fun (S : Set ι) (u : ∀ i : S, Y i.val) (i : ι) =>
    if h : i ∈ S then u ⟨i,h⟩ else z i
  have me (S : Set ι) : Measurable (fill S) := by
    apply Measurable.of_eval
    intro i
    by_cases h : i ∈ S
    · simp only [fill,dite_eq_left h]; exact measurable_pi_apply _
    · simp only [fill,dite_eq_right h]; exact measurable_const
  have H := (ind.indepFun_set A B dis (fun i => measurable_pi_apply i)).comp
    (mf.comp (me A)) (mg.comp (me B))
  have eq {T : Type} {q : (∀ i, Y i) → T} (S : Set ι)
      (lq : ∀ x y, (∀ i ∈ S, x i = y i) → q x = q y) :
      (q ∘ fill S) ∘ (fun (x : ∀ i, Y i) (j : S) => x j.val) = q := by
    funext x
    apply lq
    intro i hi
    simp only [fill,dite_eq_left hi]
  rwa [eq A lf,eq B lg] at H

theorem reverse_head_law (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ} (size : (h:ℝ)+2 = actualStart K) (sg : Bool) (s : ℝ)
    {m : ℕ} (mk : m ≤ K) :
    MeasurePreserving (fun z => (reverseSplit m (reversePhysicalHistory F h K sg s z)).1)
      W (reverseProposals F s m) := by
  let a := fun i : Fin m => K-(i.val+1)
  have inj : Function.Injective a := by
    intro i j e
    unfold a at e
    exact Fin.ext (by omega)
  let g (i : Fin m) (x : SignBlock F (2^(a i))) :=
    (reversePhysicalBlock F s (i.isLt.trans_le mk)).path (cutSign sg x.1)
  have mg (i) : Measurable (g i) := (reversePhysicalBlock F s (i.isLt.trans_le mk)).path_meas.comp
    ((cutSign_meas sg).comp measurable_fst)
  have iid := (ind.precomp inj).comp g mg
  have law (i : Fin m) := ((reversePhysicalBlock_law F s (i.isLt.trans_le mk)).comp
    ((cutSign_pres F.μ sg).comp (noise (a i)))).hasLaw
  have eq : (fun z => (reverseSplit m (reversePhysicalHistory F h K sg s z)).1) =
      fun z i => g i (z (a i)) :=
    funext fun z => funext fun i => reverse_physical_row F size sg s z (i.isLt.trans_le mk)
  rw [eq]
  exact ⟨Measurable.of_eval (fun i => (mg i).comp (measurable_pi_apply _)),(iid.hasLaw_pi law).map_eq⟩

theorem reverse_physical_product (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ} (size : (h:ℝ)+2 = actualStart K) (sg : Bool) (s : ℝ)
    {m : ℕ} (mk : m ≤ K) :
    ∃ σ : Measure ReverseHistory, IsProbabilityMeasure σ ∧
      MeasurePreserving (reverseSplit m ∘ reversePhysicalHistory F h K sg s)
        W ((reverseProposals F s m).prod σ) := by
  let R := reverseSplit m ∘ reversePhysicalHistory F h K sg s
  have p := reverse_head_law F W ind noise size sg s mk
  have q : Measurable (Prod.snd ∘ R) := measurable_snd.comp
    ((reverseSplit_continuous m).measurable.comp (reversePhysicalHistory_meas ..))
  have ip : IndepFun (Prod.fst ∘ R) (Prod.snd ∘ R) W := by
    refine independent_coordinate_factors ind (A := Set.Ici (K-m)) (B := Set.Iio (K-m))
      (Set.disjoint_left.mpr fun i h h' => (not_lt.mpr (show K-m ≤ i from h)) h') p.measurable q ?_ ?_
    · intro x y he
      funext i
      change reverseRows (reversePhysicalHistory F h K sg s x) i.val =
        reverseRows (reversePhysicalHistory F h K sg s y) i.val
      rw [reverse_physical_row F size sg s x (i.isLt.trans_le mk),
        reverse_physical_row F size sg s y (i.isLt.trans_le mk),he _ (by rw [Set.mem_Ici]; omega)]
    · intro x y he
      funext j
      ext t
      change reversePhysicalHistory F h K sg s x (m+j) t = reversePhysicalHistory F h K sg s y (m+j) t
      rw [reverse_history_read F size,reverse_history_read F size]
      apply sum_congr rfl
      intro i hi
      rw [he i (show i < K-m by rw [Finset.mem_range] at hi; omega)]
  have push : MeasurePreserving (Prod.snd ∘ R) W (W.map (Prod.snd ∘ R)) := ⟨q,rfl⟩
  refine ⟨_,(Measure.isProbabilityMeasure_map_iff q.aemeasurable).mpr inferInstance,?_,
    (ip.hasLaw_prod p.hasLaw push.hasLaw).map_eq⟩
  exact (reverseSplit_continuous m).measurable.comp (reversePhysicalHistory_meas ..)

#print axioms reverse_physical_product
end KiwiLean.R033
