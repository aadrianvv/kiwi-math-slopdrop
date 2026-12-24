import KiwiLean.P5a.EventKernel

/-! A single joint transition for two clocks. Distances are relative
to the current position. The three outputs are the next common event,
clock A's eventual exit and clock B's eventual exit. The latter two
are a marginal certificate, not fresh randomness to disclose to a
stopping rule. At least one of them equals the event itself. -/
namespace KiwiLean.P5a.Crossing
open scoped ENNReal
noncomputable section

structure Gap where
  l : ℝ
  u : ℝ
  left : 0 < l
  right : 0 < u

namespace Gap
variable (A B : Gap)

def meet : Gap :=
  ⟨min A.l B.l,min A.u B.u,lt_min A.left B.left,lt_min A.right B.right⟩

def endpoint (b : Bool) : ℝ := if b then A.u else -A.l

def exit : PMF ℝ := mix A.left A.right (PMF.pure (-A.l)) (PMF.pure A.u)

/-- A barrier already hit has no additional move. -/
def complete (y : ℝ) : PMF ℝ :=
  if h : -A.l < y ∧ y < A.u then
    mix (sub_pos.mpr h.1) (sub_pos.mpr h.2) (PMF.pure (-A.l)) (PMF.pure A.u)
  else PMF.pure y

theorem reached {y : ℝ} (hy : y = -A.l ∨ y = A.u) : A.complete y = PMF.pure y := by
  have hn : ¬ (-A.l < y ∧ y < A.u) := fun h ↦ hy.elim h.1.ne' h.2.ne
  rw [complete,dite_eq_right hn]

theorem complete_mass {y : ℝ} (hl : -A.l ≤ y) (hu : y ≤ A.u) (z : ℝ) :
    (A.complete y z).toReal =
      ((A.u-y)*Net.atom (-A.l) z + (y+A.l)*Net.atom A.u z)/(A.l+A.u) := by
  unfold Net.atom
  have hd := (add_pos A.left A.right).ne'
  rcases hl.eq_or_lt with he | ha
  · rw [← he,A.reached (.inl rfl),neg_add_cancel,zero_mul,add_zero,
      show A.u - -A.l = A.l+A.u by ring,mul_div_cancel_left₀ _ hd]
  rcases hu.eq_or_lt with he | hb
  · rw [he,A.reached (.inr rfl),sub_self,zero_mul,zero_add,add_comm A.u A.l,
      mul_div_cancel_left₀ _ hd]
  rw [complete,dite_eq_left ⟨ha,hb⟩,mix_apply,
    show y - -A.l+(A.u-y) = A.l+A.u by ring,sub_neg_eq_add]

theorem project (hl : B.l ≤ A.l) (hu : B.u ≤ A.u) :
    (coin B.left B.right).bind (fun b ↦ A.complete (B.endpoint b)) = A.exit := by
  have he : (coin B.left B.right).bind (fun b ↦ A.complete (B.endpoint b)) =
      mix B.left B.right (A.complete (-B.l)) (A.complete B.u) := by
    unfold mix
    congr 1
    funext b
    cases b <;> rfl
  rw [he,exit]
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [mix_apply,mix_apply,
    A.complete_mass (neg_le_neg hl) ((neg_nonpos.mpr B.left.le).trans A.right.le),
    A.complete_mass ((neg_nonpos.mpr A.left.le).trans B.right.le) hu]
  unfold Net.atom
  rw [div_eq_iff (add_pos B.left B.right).ne']
  ring

abbrev Output := ℝ × ℝ × ℝ

def settle (y : ℝ) : PMF Output :=
  (A.complete y).bind fun x ↦ (B.complete y).bind fun z ↦ PMF.pure (y,x,z)

/-- Only the first position is revealed. Any clock reaching it is
renewed; when both boundaries coincide both clocks are renewed. -/
def coupled : PMF Output :=
  (coin (A.meet B).left (A.meet B).right).bind fun b ↦
    A.settle B ((A.meet B).endpoint b)

theorem settle_event (y : ℝ) : (A.settle B y).map Prod.fst = PMF.pure y := by
  simp only [settle,PMF.map_bind,PMF.pure_map,PMF.bind_const]

theorem settle_left (y : ℝ) : (A.settle B y).map (fun p ↦ p.2.1) = A.complete y := by
  simp only [settle,PMF.map_bind,PMF.pure_map,PMF.bind_const,PMF.bind_pure]

theorem settle_right (y : ℝ) : (A.settle B y).map (fun p ↦ p.2.2) = B.complete y := by
  simp only [settle,PMF.map_bind,PMF.pure_map,PMF.bind_pure,PMF.bind_const]

theorem marginals :
    (A.coupled B).map Prod.fst = (A.meet B).exit ∧
    (A.coupled B).map (fun p ↦ p.2.1) = A.exit ∧
    (A.coupled B).map (fun p ↦ p.2.2) = B.exit := by
  constructor
  · simp only [coupled,PMF.map_bind,settle_event]
    unfold exit mix
    congr 1
    funext b
    cases b <;> rfl
  constructor
  · simp only [coupled,PMF.map_bind,settle_left]
    exact A.project (A.meet B) (min_le_left _ _) (min_le_left _ _)
  · simp only [coupled,PMF.map_bind,settle_right]
    exact B.project (A.meet B) (min_le_right _ _) (min_le_right _ _)

theorem support_event {p : Output} (hp : p ∈ (A.coupled B).support) :
    (p.1 = -(A.meet B).l ∨ p.1 = (A.meet B).u) ∧
    ((p.1 = -A.l ∨ p.1 = A.u) → p.2.1 = p.1) ∧
    ((p.1 = -B.l ∨ p.1 = B.u) → p.2.2 = p.1) := by
  unfold coupled at hp
  obtain ⟨b,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hp
  unfold settle at h
  obtain ⟨x,hx,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨z,hz,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp h
  refine ⟨?_,?_,?_⟩
  · cases b
    · exact .inl rfl
    · exact .inr rfl
  · intro hn
    rw [A.reached hn] at hx
    exact (PMF.mem_support_pure_iff _ _).mp hx
  · intro hn
    rw [B.reached hn] at hz
    exact (PMF.mem_support_pure_iff _ _).mp hz

theorem at_least_one {p : Output} (hp : p ∈ (A.coupled B).support) :
    p.2.1 = p.1 ∨ p.2.2 = p.1 := by
  obtain ⟨he,h₁,h₂⟩ := A.support_event B hp
  rcases he with hl | hu
  · rcases le_total A.l B.l with h | h
    · exact .inl (h₁ (.inl (hl.trans (congrArg Neg.neg (min_eq_left h)))))
    · exact .inr (h₂ (.inl (hl.trans (congrArg Neg.neg (min_eq_right h)))))
  · rcases le_total A.u B.u with h | h
    · exact .inl (h₁ (.inr (hu.trans (min_eq_left h))))
    · exact .inr (h₂ (.inr (hu.trans (min_eq_right h))))

end Gap
#print axioms Gap.marginals
#print axioms Gap.support_event
#print axioms Gap.at_least_one
end
end KiwiLean.P5a.Crossing
