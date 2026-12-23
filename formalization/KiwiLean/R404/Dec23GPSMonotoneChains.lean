import KiwiLean.R404.Dec23GPSHereditaryMetric
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Instances.Rat

/-! Compact rational skeleton and its canonical càdlàg extension for
monotone paths of hereditary crossing configurations. No regularity of an
individual crossing indicator in the state topology is assumed. -/
noncomputable section
open Real Set Filter TopologicalSpace
open scoped Topology
namespace KiwiLean.R404.GPSHereditary
variable {X : Type*} [TopologicalSpace X] {r : X → X → Prop}

def Included (a b : State r) := a.crossed ⊆ b.crossed

theorem included_closed [Approximating r] : IsClosed {p : State r × State r | Included p.1 p.2} := by
  apply isOpen_compl_iff.mp
  have E : {p : State r × State r | Included p.1 p.2}ᶜ = ⋃ y : X, hit {z | r y z} ×ˢ miss y := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨x,yes,no⟩ := not_subset.mp h
      obtain ⟨y,_,rel,mis⟩ := dense_miss_predecessor dense_univ no
      exact mem_iUnion.mpr ⟨y,⟨x,rel,yes⟩,mis⟩
    · intro h sub
      obtain ⟨y,⟨x,rel,yes⟩,mis⟩ := mem_iUnion.mp h
      exact mis (sub (a.lower rel yes))
  rw [E]
  exact isOpen_iUnion fun y => (isOpen_hit (OpenUpper.above_open y)).prod (isOpen_miss y)

def IsChain (c : ℚ → State r) : Prop := ∀ p q, p ≤ q → Included (c p) (c q)
abbrev Chain (r : X → X → Prop) := {c : ℚ → State r // IsChain c}

theorem isClosed_chain [Approximating r] : IsClosed {c : ℚ → State r | IsChain c} := by
  have E : {c : ℚ → State r | IsChain c} = ⋂ p : ℚ, ⋂ q : ℚ, ⋂ (_ : p ≤ q),
      {c | Included (c p) (c q)} := by ext c; simp [IsChain]
  rw [E]
  exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun _ =>
    (included_closed (r:=r)).preimage (show Continuous (fun c : ℚ → State r => (c p,c q)) from
      (continuous_apply p).prodMk (continuous_apply q))

instance [Approximating r] : CompactSpace (Chain r) := isCompact_iff_compactSpace.mp (isClosed_chain (r:=r)).isCompact

def after (c : Chain r) (t : ℝ) : State r where
  crossed := ⋂ q : {q : ℚ // t < (q:ℝ)}, (c.val q.val).crossed
  closed := isClosed_iInter (fun q => (c.val q.val).closed)
  lower := fun h k => mem_iInter.mpr (fun q => (c.val q.val).lower h (mem_iInter.mp k q))

def before [OpenUpper r] (c : Chain r) (t : ℝ) : State r where
  crossed := closure (⋃ q : {q : ℚ // (q:ℝ)<t}, (c.val q.val).crossed)
  closed := isClosed_closure
  lower := by
    intro x y hxy hy
    obtain ⟨z,hxz,hz⟩ := mem_closure_iff.mp hy {z | r x z} (OpenUpper.above_open x) hxy
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    exact subset_closure (mem_iUnion.mpr ⟨q,(c.val q.val).lower hxz hq⟩)

theorem mem_after {c : Chain r} {t : ℝ} {x : X} :
    x ∈ (after c t).crossed ↔ ∀ q : ℚ, t < (q:ℝ) → x ∈ (c.val q).crossed :=
  mem_iInter.trans Subtype.forall
theorem after_increasing (c : Chain r) {s t : ℝ} (h : s ≤ t) : Included (after c s) (after c t) :=
  fun _ hx => mem_after.mpr (fun q hq => mem_after.mp hx q (h.trans_lt hq))

theorem tendsto_state {ι : Type*} {l : Filter ι} {f : ι → State r} {a : State r}
    (m : ∀ x ∉ a.crossed, ∀ᶠ i in l, x ∉ (f i).crossed)
    (h : ∀ U : Set X, IsOpen U → a ∈ hit U → ∀ᶠ i in l, f i ∈ hit U) : Tendsto f l (𝓝 a) := by
  change l.map f ≤ 𝓝 a
  change l.map f ≤ @nhds _ (generateFrom (basic r)) a
  rw [nhds_generateFrom]
  simp only [le_iInf₂_iff,Filter.le_principal_iff]
  rintro B ⟨ha,(⟨x,rfl⟩|⟨U,op,rfl⟩)⟩
  · exact m x ha
  · exact h U op ha

theorem rational_right_limit (c : Chain r) {ι : Type*} {l : Filter ι} {q : ι → ℚ} {t : ℝ}
    (lim : Tendsto (fun i => (q i:ℝ)) l (𝓝 t)) (above : ∀ᶠ i in l, t < (q i:ℝ)) :
    Tendsto (fun i => c.val (q i)) l (𝓝 (after c t)) := by
  apply tendsto_state
  · intro x hx
    obtain ⟨p,hp,missed⟩ := not_forall.mp (mem_after.not.mp hx) |>.imp (fun p h => not_imp.mp h)
    filter_upwards [lim.eventually (eventually_lt_nhds hp)] with i hi hxi
    exact missed (c.property _ _ (by exact_mod_cast hi.le) hxi)
  · rintro U _ ⟨x,xU,xc⟩
    filter_upwards [above] with i hi
    exact ⟨x,xU,mem_after.mp xc _ hi⟩

theorem after_isCadlag [OpenUpper r] (c : Chain r) : IsCadlag (after c) := by
  constructor
  · intro t
    apply tendsto_state
    · intro x hx
      obtain ⟨q,hq,no⟩ := not_forall.mp (mem_after.not.mp hx) |>.imp (fun q h => not_imp.mp h)
      filter_upwards [(eventually_lt_nhds hq).filter_mono nhdsWithin_le_nhds] with s hs hxs
      exact no (mem_after.mp hxs _ hs)
    · rintro U _ ⟨x,xU,xc⟩
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      exact ⟨x,xU,after_increasing c hs.le xc⟩
  · intro t
    refine ⟨before c t,tendsto_state ?_ ?_⟩
    · intro x hx
      filter_upwards [self_mem_nhdsWithin] with s (hs : s<t) hxs
      obtain ⟨q,sq,qt⟩ := exists_rat_btwn hs
      exact hx (subset_closure (mem_iUnion.mpr ⟨⟨q,qt⟩,mem_after.mp hxs q sq⟩))
    · rintro U op ⟨x,xU,xc⟩
      obtain ⟨y,yU,iy⟩ := mem_closure_iff.mp xc U op xU
      obtain ⟨q,yq⟩ := mem_iUnion.mp iy
      filter_upwards [(eventually_gt_nhds q.property).filter_mono nhdsWithin_le_nhds] with s hs
      exact ⟨y,yU,mem_after.mpr (fun p hp => c.property _ _ (by exact_mod_cast (hs.trans hp).le) yq)⟩

#print axioms included_closed
#print axioms isClosed_chain
#print axioms rational_right_limit
#print axioms after_isCadlag
end KiwiLean.R404.GPSHereditary
