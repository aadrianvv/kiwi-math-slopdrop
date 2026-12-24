import KiwiLean.R552.PatternCompactness

/-!
# Vacancy profile from the marked-edge recursion

In a residual block `c j` counts matchings missing exactly `j` vertices
of the smaller side. The assumed marked-edge recursion records the error
in the average number of possible augmenting edges. An error tending to
zero gives the required factorial law at every fixed defect.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Nat Topology
namespace KiwiLean.R552.Profile

def localEntry (d l : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℝ :=
  (c j : ℝ) / (c 0 : ℝ) / (d : ℝ)^j / (l ! : ℝ)

lemma localEntry_zero {c : ℕ → ℕ} (hc : 0 < c 0) (d l : ℕ) :
    localEntry d l c 0 = site l 0 := by
  have hn : (c 0 : ℝ) ≠ 0 := by positivity
  simp [localEntry,site,hn]

variable {γ : Type*} {L : Filter γ} {d m : γ → ℕ} {l : ℕ} {c : γ → ℕ → ℕ}

/-- The exact one-step equation after exposing the pattern, with its
vanishing slack. This hypothesis is about one residual block at a time. -/
def MarkedSteps (L : Filter γ) (m : γ → ℕ) (l : ℕ) (c : γ → ℕ → ℕ) : Prop :=
  ∀ j : ℕ, ∃ E : γ → ℝ, Tendsto E L (𝓝 0) ∧ ∀ᶠ n in L,
    ((m n : ℝ) - j) * c n j = ((j+1 : ℝ) * (j+1+l : ℝ) - E n) * c n (j+1)

theorem localEntry_limit (hd : Tendsto d L atTop)
    (hm : Tendsto (fun n => (m n : ℝ) / d n) L (𝓝 1))
    (hc : ∀ᶠ n in L, 0 < c n 0) (hs : MarkedSteps L m l c) (k : ℕ) :
    Tendsto (fun n => localEntry (d n) l (c n) k) L (𝓝 (site l k)) := by
  refine site_of_steps (a := fun n => localEntry (d n) l (c n))
    (hc.mono fun _ h => localEntry_zero h _ _) ?_ k
  intro j
  let K := ((j+1 : ℝ) * (j+1+l : ℝ))
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨E,hE,hstep⟩ := hs j
  refine ⟨fun n => (((m n : ℝ) - j) / d n) / (K-E n),?_,?_⟩
  · have h1 : Tendsto (fun n => (j : ℝ) / d n) L (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
    have h2 : Tendsto (fun n => ((m n : ℝ) - j) / d n) L (𝓝 1) := by
      simpa only [sub_div, sub_zero] using hm.sub h1
    have h3 : Tendsto (fun n => K-E n) L (𝓝 K) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := K)).sub hE
    simpa only [Pi.div_apply,one_div,K] using! h2.div h3 hK.ne'
  · filter_upwards [hstep, hE.eventually_lt_const hK] with n hn hen
    have hk : K-E n ≠ 0 := (sub_pos.mpr hen).ne'
    have h : (c n (j+1) : ℝ) = ((m n : ℝ) - j) * c n j / (K-E n) := by
      rw [eq_div_iff hk,mul_comm]
      exact hn.symm
    rw [localEntry,h,localEntry,pow_succ]
    simp only [div_eq_mul_inv,mul_inv]
    ring

/-- Raw nonnegative integer completion counts indexed by retained
patterns. Any finite number of patterns per type is allowed. -/
structure Completions (q s : ℕ) (d : ℕ → ℕ) (α β : Type*) where
  shape : α → Shape (Fin q)
  shifts : ∀ a, (shape a).shift ≤ s
  states : α → ℕ → Finset β
  size : α → ℕ → β → Fin q → ℕ
  count : α → ℕ → β → Fin q → ℕ → ℕ
  saturated : ∀ a n x, x ∈ states a n → ∀ i, 0 < count a n x i 0
  sizes : ∀ a i, Tendsto (fun z : ℕ × β => (size a z.1 z.2 i : ℝ) / d z.1)
    (along (states a)) (𝓝 1)
  steps : ∀ a i, MarkedSteps (along (states a))
    (fun z => size a z.1 z.2 i) ((shape a).gap i) (fun z => count a z.1 z.2 i)

namespace Completions

variable {q s : ℕ} {α β : Type*} {d : ℕ → ℕ} (C : Completions q s d α β)

def amplitude (a : α) (n : ℕ) (x : β) : ℝ :=
  (∏ i, (C.count a n x i 0 : ℝ) * (((C.shape a).gap i)! : ℝ)) /
    ((d n)! : ℝ)^q / (d n : ℝ)^(C.shape a).shift

def patterns (hd : Tendsto d atTop atTop) : Patterns q s α β where
  shape := C.shape
  shifts := C.shifts
  states := C.states
  root := C.amplitude
  entry a n x i := localEntry (d n) ((C.shape a).gap i) (C.count a n x i)
  positive a n x _ := by unfold amplitude; positivity
  nonneg a n x _ i j := by unfold localEntry; positivity
  zero a n x hx i := localEntry_zero (C.saturated a n x hx i) _ _
  limits a i j := by
    refine localEntry_limit (d := fun z : ℕ × β => d z.1) (hd.comp (tendsto_along (C.states a)))
      (C.sizes a i) ?_ (C.steps a i) j
    rw [eventually_along]
    exact Eventually.of_forall fun n x hx => C.saturated a n x hx i

#print axioms localEntry_limit
#print axioms patterns
end Completions
end KiwiLean.R552.Profile
