import KiwiLean.S0012.FreshSelection
import KiwiLean.S0012.TreeBoundary

/-! Independent child choices at the countably many vertices, followed from
the root, realize an actual probability on the LPP ray space. A visited
prefix never reads its own next choice, giving the exact cylinder recursion. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

instance instAddressMeasurable : MeasurableSpace Address := ⊤
instance instAddressDiscrete : DiscreteMeasurableSpace Address := ⟨fun _ => trivial⟩

abbrev ChoiceTable := Address → ℕ

def walkPrefix (T : ChoiceTable) : ℕ → Address
  | 0 => []
  | n+1 => walkPrefix T n ++ [T (walkPrefix T n)]

@[simp] theorem walkPrefix_length (T : ChoiceTable) (n : ℕ) : (walkPrefix T n).length=n := by
  induction n with | zero => rfl | succ n ih => simp [walkPrefix,ih]

def readChoice (T : ChoiceTable) (n : ℕ) := T (walkPrefix T n)

def choiceRay (T : ChoiceTable) : BoundaryRay := ⟨readChoice T⟩

@[simp] theorem choice_prefix (T : ChoiceTable) (n : ℕ) : rayPrefix (choiceRay T).seq n = walkPrefix T n := by
  induction n with | zero => rfl | succ n ih => rw [prefix_succ,ih]; rfl

private theorem measurable_lookup : Measurable (fun p : ChoiceTable × Address => p.1 p.2) :=
  measurable_from_prod_countable_left (f:=fun p : ChoiceTable × Address => p.1 p.2) (fun v => measurable_pi_apply v)

theorem measurable_walkPrefix (n : ℕ) : Measurable (fun T => walkPrefix T n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hc : Measurable (fun T : ChoiceTable => T (walkPrefix T n)) := measurable_lookup.comp (measurable_id.prodMk ih)
    exact (measurable_of_countable (fun p : Address × ℕ => p.1 ++ [p.2])).comp (ih.prodMk hc)

theorem walkPrefix_past_eq {n : ℕ} {T U : ChoiceTable} (h : EqOn T U {v | v.length<n}) :
    walkPrefix T n=walkPrefix U n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun v hv => h (show v ∈ {v : Address | v.length<n+1} from Nat.lt_succ_of_lt hv))
    simp only [walkPrefix,he]
    rw [h (show walkPrefix U n ∈ {v : Address | v.length<n+1} by simp)]

theorem continuous_boundary_mk : Continuous BoundaryRay.mk := by
  apply continuous_iff_continuousAt.mpr; intro x
  rw [ContinuousAt,Metric.tendsto_nhds]; intro ε hε
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [(PiNat.isOpen_cylinder (fun _ => ℕ) x n).mem_nhds (PiNat.self_mem_cylinder x n)] with y hy
  exact ((mem_rayCylinder_iff ⟨x⟩ ⟨y⟩ n).mp hy).trans_lt hn

theorem measurable_choiceRay : Measurable choiceRay := by
  apply continuous_boundary_mk.measurable.comp
  exact measurable_pi_iff.mpr (fun n => measurable_lookup.comp (measurable_id.prodMk (measurable_walkPrefix n)))

variable (P : Address → Measure ℕ) [∀ v, IsProbabilityMeasure (P v)]

def choiceFlow : Measure BoundaryRay := (Measure.infinitePi P).map choiceRay

instance : IsProbabilityMeasure (choiceFlow P) := by
  unfold choiceFlow; infer_instance

theorem choiceFlow_cone_append (v : Address) (i : ℕ) :
    choiceFlow P (addressCone (v++[i])) = choiceFlow P (addressCone v) * P v {i} := by
  let S : Set Address := {u | u.length < v.length}
  let A : Set ChoiceTable := {T | walkPrefix T v.length = v}
  let B : Set ChoiceTable := {T | T v = i}
  have he (u : Address) : choiceRay ⁻¹' addressCone u = {T | walkPrefix T u.length=u} := by
    ext T; change rayPrefix (choiceRay T).seq u.length=u ↔ walkPrefix T u.length=u; rw [choice_prefix]
  have hA : MeasurableSet[coords S] A := by
    have hm : Measurable[coords S] (fun T => walkPrefix T v.length) :=
      measurable_of_reads_only (measurable_walkPrefix _) (fun _ _ h => walkPrefix_past_eq h)
    exact hm (measurableSet_singleton v)
  have hB : MeasurableSet[coords ({v}:Set Address)] B :=
    (measurable_coordOn (Set.mem_singleton v)) (measurableSet_singleton i)
  have hd : Disjoint S {v} := Set.disjoint_singleton_right.mpr (show ¬ v.length<v.length from lt_irrefl _)
  have hind : Indep (coords S) (coords {v}) (Measure.infinitePi P) :=
    indep_iSup_of_disjoint (fun u => (measurable_pi_apply u).comap_le)
      (iIndepFun_infinitePi (P := P) (X := fun _ x => x) (by fun_prop)) hd
  have hsucc : choiceRay ⁻¹' addressCone (v++[i]) = A ∩ B := by
    rw [he]; ext T
    change walkPrefix T (v++[i]).length=v++[i] ↔ walkPrefix T v.length=v ∧ T v=i
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,walkPrefix]
    constructor
    · intro h
      have hp : walkPrefix T v.length = v := by simpa using congrArg List.dropLast h
      refine ⟨hp,?_⟩; rw [hp] at h; simpa using List.append_cancel_left h
    · rintro ⟨h,hh⟩; rw [h,hh]
  rw [choiceFlow,Measure.map_apply measurable_choiceRay (measurable_addressCone _),hsucc,
    (Indep_iff _ _ _).mp hind _ _ hA hB,Measure.map_apply measurable_choiceRay (measurable_addressCone _),he]
  rw [show Measure.infinitePi P B = P v {i} from
     (measurePreserving_eval_infinitePi P v).measure_preimage (measurableSet_singleton i).nullMeasurableSet]

@[simp] theorem choiceFlow_cone_nil : choiceFlow P (addressCone [])=1 := by
  have he : addressCone []=univ := by ext x; simp [addressCone]
  rw [he,measure_univ]

#print axioms choiceFlow_cone_append
end
end KiwiLean.S0012
