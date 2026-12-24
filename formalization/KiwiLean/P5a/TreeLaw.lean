module

public import KiwiLean.P5a.Concatenate
public import KiwiLean.P5a.Offspring
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Nat.Pairing

/-!
# Truncated geometric Galton–Watson forests

The constructor for a nonempty forest samples the first tree independently
of the tail. A depth-zero tree is a leaf, and at each successive depth the
number of children has the critical geometric distribution.
-/

@[expose] public section

namespace KiwiLean.P5a.Forest

private def forestCode : List Tree → ℕ
  | [] => 0
  | .node cs :: ts => Nat.pair (forestCode cs) (forestCode ts) + 1

private theorem forestCode_injective : Function.Injective forestCode := by
  intro f
  induction f using forestCode.induct with
  | case1 =>
    rintro (_ | ⟨⟨_⟩, _⟩) <;> simp [forestCode]
  | case2 cs ts hc ht =>
    rintro (_ | ⟨⟨ds⟩, us⟩) he
    · simp [forestCode] at he
    simp only [forestCode, Nat.succ.injEq, Nat.pair_eq_pair] at he
    rw [hc he.1, ht he.2]

instance : Countable Tree :=
  Function.Injective.countable (f := fun t : Tree => forestCode [t])
    fun _ _ h => List.singleton_inj.mp (forestCode_injective h)

instance : MeasurableSpace Tree := ⊤

instance : MeasurableSingletonClass Tree := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : MeasurableSpace (List Tree) := ⊤

instance : MeasurableSingletonClass (List Tree) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

noncomputable section

/-- Geometric offspring count on the nonnegative integers. -/
def geometric : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (generationMass 1 n), by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (generationMass_nonneg 1)
      (hasSum_generationMass 1).summable, (hasSum_generationMass 1).tsum_eq, ENNReal.ofReal_one]⟩

/-- An ordered list of `m` independent trees of law `p`. -/
def forestLaw (p : PMF Tree) : ℕ → PMF (List Tree)
  | 0 => PMF.pure []
  | m + 1 => p.bind fun t => (forestLaw p m).map (List.cons t)

/-- A single tree grown for `a` generations beyond its root. -/
def treeLaw : ℕ → PMF Tree
  | 0 => PMF.pure (.node [])
  | a + 1 => geometric.bind fun n => (forestLaw (treeLaw a) n).map Tree.node

theorem geometric_apply (n : ℕ) : geometric n = ENNReal.ofReal (generationMass 1 n) := rfl

theorem geometric_toReal (n : ℕ) : (geometric n).toReal = generationMass 1 n :=
  ENNReal.toReal_ofReal (generationMass_nonneg 1 n)

@[simp] theorem forestLaw_zero (p : PMF Tree) : forestLaw p 0 = PMF.pure [] := rfl

theorem forestLaw_succ (p : PMF Tree) (m : ℕ) :
    forestLaw p (m+1) = p.bind fun t => (forestLaw p m).map (List.cons t) := rfl

@[simp] theorem treeLaw_zero : treeLaw 0 = PMF.pure (.node []) := rfl

theorem treeLaw_succ (a : ℕ) :
    treeLaw (a+1) = geometric.bind fun n => (forestLaw (treeLaw a) n).map Tree.node := rfl

theorem forestLaw_length {p : PMF Tree} {m : ℕ} {f : List Tree}
    (hf : f ∈ (forestLaw p m).support) : f.length = m := by
  induction m generalizing f with
  | zero => simp [forestLaw] at hf; simp [hf]
  | succ m ih =>
    rw [forestLaw_succ, PMF.mem_support_bind_iff] at hf
    obtain ⟨t, _, ht⟩ := hf
    obtain ⟨g, hg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    rw [List.length_cons, ih hg]

theorem forestLaw_append (p : PMF Tree) (m n : ℕ) :
    ((forestLaw p m).bind fun f => (forestLaw p n).map (fun g => f ++ g)) =
      forestLaw p (m+n) := by
  induction m with
  | zero => simp [PMF.map, Function.comp_def]
  | succ m ih =>
    rw [forestLaw_succ, PMF.bind_bind, Nat.succ_add, forestLaw_succ, ← ih]
    simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, List.cons_append]

theorem forestLaw_map_length (p : PMF Tree) (m : ℕ) :
    (forestLaw p m).map List.length = PMF.pure m := by
  induction m with
  | zero => rw [forestLaw_zero, PMF.pure_map]; rfl
  | succ m ih =>
    rw [forestLaw_succ, PMF.map_bind]
    have he (t : Tree) : ((forestLaw p m).map (List.cons t)).map List.length =
        PMF.pure (m+1) := by
      rw [PMF.map_comp, show List.length ∘ List.cons t = Nat.succ ∘ List.length from rfl,
        ← PMF.map_comp, ih, PMF.pure_map]
    simp only [he, PMF.bind_const]

theorem forestLaw_pure (t : Tree) (m : ℕ) :
    forestLaw (PMF.pure t) m = PMF.pure (List.replicate m t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [forestLaw_succ, PMF.pure_bind, ih, PMF.pure_map, List.replicate_succ]

/-- The root is the only vertex in generation zero at every truncation depth. -/
theorem treeLaw_generation_zero (a : ℕ) :
    (treeLaw a).map (fun t => (generation 0 [t]).length) = PMF.pure 1 :=
  PMF.map_const _ _

/-- The number of children has the original geometric law whenever the tree
is grown for at least one generation. -/
theorem treeLaw_generation_one (a : ℕ) :
    (treeLaw (a+1)).map (fun t => (generation 1 [t]).length) = geometric := by
  rw [treeLaw_succ, PMF.map_bind]
  have he (n : ℕ) :
      ((forestLaw (treeLaw a) n).map Tree.node).map (fun t => (generation 1 [t]).length) =
        PMF.pure n := by
    rw [PMF.map_comp]
    simpa only [Function.comp_def, generation, children, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] using forestLaw_map_length (treeLaw a) n
  simp only [he, PMF.bind_pure]

/-- The probability of any given forest factors over its roots. -/
theorem forestLaw_apply_cons (p : PMF Tree) (m : ℕ) (t : Tree) (f : List Tree) :
    forestLaw p (m+1) (t :: f) = p t * forestLaw p m f := by
  classical
  rw [forestLaw_succ, PMF.bind_apply, tsum_eq_single t]
  · simp [PMF.map_apply]
  · intro u hu
    simp [PMF.map_apply, Ne.symm hu]

theorem forestLaw_apply (p : PMF Tree) (f : List Tree) :
    forestLaw p f.length f = (f.map (fun t => p t)).prod := by
  induction f with
  | nil => simp
  | cons t f ih =>
    rw [List.length_cons, forestLaw_apply_cons, ih, List.map_cons, List.prod_cons]

/-- The recursive probability of an ordered tree factors into the geometric
offspring probability and the probabilities of all its child trees. -/
theorem treeLaw_apply_node (a : ℕ) (cs : List Tree) :
    treeLaw (a+1) (.node cs) = geometric cs.length * forestLaw (treeLaw a) cs.length cs := by
  classical
  rw [treeLaw_succ, PMF.bind_apply, tsum_eq_single cs.length]
  · simp [PMF.map_apply]
  · intro n hn
    have h : forestLaw (treeLaw a) n cs = 0 := by
      by_contra hc
      exact hn (forestLaw_length ((PMF.mem_support_iff _ _).mpr hc)).symm
    simp [PMF.map_apply, h]

end
end KiwiLean.P5a.Forest
