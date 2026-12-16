import KiwiLean.R403GramBound

/-!
# R403 Part II §3: completion of the bounded-column estimates

We use closed sublevel sets of the row cost, in the ordinary Hilbert-row
topology. This suffices for limits of spectral filters and for propagation
through products. No unbounded multiplication operator is introduced.
-/

open Filter Set Topology
open scoped ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.ColumnSystem

local notation "adj" => ContinuousLinearMap.adjoint

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ColumnSystem F H} {U V : H →L[ℂ] H} {d e : ℝ}

def Additive (C : ColumnSystem F H) : Prop :=
  ∀ {A B a b}, C.pair A a → C.pair B b → C.pair (A+B) (a+b)

def ball (C : ColumnSystem F H) (ι : Type*) [Fintype ι] (d : ℝ) : Set (ι → H) :=
  {u | ∃ r : C.Row ι, r.a = u ∧ r.cost ≤ d}

def Bound (C : ColumnSystem F H) {ι : Type*} [Fintype ι] (x : ι → H) (d : ℝ) : Prop :=
  x ∈ closure (C.ball ι d)

section Rows
variable {ι : Type*} [Fintype ι] {x y : ι → H}

lemma Row.bound (r : C.Row ι) : C.Bound r.a r.cost := subset_closure ⟨r,rfl,le_rfl⟩

lemma Bound.mono (hx : C.Bound x d) (he : d ≤ e) : C.Bound x e := by
  refine closure_mono (s := C.ball ι d) (t := C.ball ι e) ?_ hx
  rintro _ ⟨r,rfl,hr⟩
  exact ⟨r,rfl,hr.trans he⟩

lemma Bound.add (hx : C.Bound x d) (hy : C.Bound y e) (s : C.Seeds) (h : C.Additive) :
    C.Bound (x+y) (d+e) := by
  have hm : MapsTo (fun z : (ι → H) × (ι → H) ↦ z.1 + z.2)
      (C.ball ι d ×ˢ C.ball ι e) (C.ball ι (d+e)) := by
    rintro ⟨u,v⟩ ⟨⟨r,hr,hd⟩,⟨q,hq,he⟩⟩
    change r.a = u at hr
    change q.a = v at hq
    subst u v
    let p : C.Row ι :=
      ⟨fun i ↦ r.A i + q.A i, r.a + q.a, fun i ↦ h (r.pair i) (q.pair i)⟩
    exact ⟨p,rfl,(r.add_bound s q p (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (add_le_add hd he)⟩
  apply hm.closure (continuous_fst.add continuous_snd) (x := (x,y))
  rw [closure_prod_eq]
  exact ⟨hx,hy⟩

/-- The diagonal band test is closed in the ordinary row topology. -/
theorem Bound.band (hx : C.Bound x d) (s : C.Seeds)
    {A : F →L[ℂ] H} {a : H} (ha : C.pair A a) (hn : ‖A‖ ≤ 1) {P : H →L[ℂ] H}
    (hP : P = A ∘L adj A) (hid : P * P = P) (hpn : ‖P‖ ≤ 1) :
    ∑ i, ‖P (x i)‖ ^ 2 ≤ ‖a‖ * d ^ 2 := by
  have hp : P ∈ C.alg := hP.symm ▸ C.square ha
  have hclosed : IsClosed {u : ι → H | ∑ i, ‖P (u i)‖ ^ 2 ≤ ‖a‖ * d ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (s := C.ball ι d) ?_ hclosed hx
  rintro _ ⟨r,rfl,hr⟩
  have h := r.cost_left s hp
  have he : (r.left hp).cost ≤ d :=
    h.trans ((mul_le_of_le_one_left r.cost_nonneg hpn).trans hr)
  refine ((r.left hp).band_estimate s ha hn ?_).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.left hp).cost_nonneg he 2) (norm_nonneg _))
  intro i
  change (A ∘L adj A) (P (r.a i)) = P (r.a i)
  rw [← hP, ← mul_apply_eq_comp, hid]

end Rows

/-- A row-size independent multiplier estimate, quantified only over
bounded columns at the input, with closed sublevels at the output. -/
def Propagates (C : ColumnSystem F H) (U : H →L[ℂ] H) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ {ι : Type} [Fintype ι] (r : C.Row ι), C.Bound (U ∘ r.a) (d * r.cost)

namespace Propagates

theorem on_bound (h : C.Propagates U d) {ι : Type} [Fintype ι]
    {x : ι → H} (hx : C.Bound x e) : C.Bound (U ∘ x) (d * e) := by
  have hm : MapsTo (fun u : ι → H ↦ U ∘ u)
      (C.ball ι e) (closure (C.ball ι (d * e))) := by
    rintro _ ⟨r,rfl,hr⟩
    exact (h.2 r).mono (mul_le_mul_of_nonneg_left hr h.1)
  have hc : Continuous (fun u : ι → H ↦ U ∘ u) :=
    continuous_pi fun i ↦ U.continuous.comp (continuous_apply i)
  have hh := hm.closure hc hx
  rwa [closure_closure] at hh

lemma of_mem (s : C.Seeds) (h : U ∈ C.alg) : C.Propagates U ‖U‖ :=
  ⟨norm_nonneg _, fun r ↦ (r.left h).bound.mono (r.cost_left s h)⟩

lemma mul (h : C.Propagates U d) (k : C.Propagates V e) :
    C.Propagates (U * V) (d * e) := by
  refine ⟨mul_nonneg h.1 k.1, fun r ↦ ?_⟩
  rw [mul_assoc]
  exact h.on_bound (k.2 r)

lemma add (h : C.Propagates U d) (k : C.Propagates V e) (s : C.Seeds) (ha : C.Additive) :
    C.Propagates (U + V) (d + e) := by
  refine ⟨add_nonneg h.1 k.1, fun r ↦ ?_⟩
  rw [add_mul]
  exact (h.2 r).add (k.2 r) s ha

lemma strong_limit {J : Type*} {l : Filter J} [l.NeBot] {W : J → H →L[ℂ] H}
    (hd : 0 ≤ d) (hn : ∀ j, C.Propagates (W j) d)
    (ht : ∀ u, Tendsto (fun j ↦ W j u) l (𝓝 (U u))) : C.Propagates U d := by
  refine ⟨hd, fun r ↦ ?_⟩
  exact isClosed_closure.mem_of_tendsto
    (f := fun j ↦ W j ∘ r.a) (tendsto_pi_nhds.mpr fun i ↦ ht (r.a i))
    (Eventually.of_forall fun j ↦ (hn j).2 r)

end Propagates

#print axioms Bound.band
#print axioms Propagates.on_bound
#print axioms Propagates.strong_limit

end KiwiLean.R403.ColumnSystem
