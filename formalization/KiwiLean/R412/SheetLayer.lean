import KiwiLean.R412.SheetTable
import KiwiLean.R412.LayerClock

/-!
# R412: the raw and normalized chart layers of a passing point

The static chart realization condition concerns sums of arbitrary
directional metrics respecting the forced zeros. The normalized
profiles inherit all such zeros from signed jumps. The LP supplies
the local dominance needed for suppression through its actual
stay and hop rows.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold.Chain

variable {X I : Type*} {n : ℕ} {D s ε lam b : ℝ} {C : Chain X n D} {x y : X}

theorem Signs.zero_net (h : C.Signs) (A : Family I X) (hs : 0 ≤ s)
    (he : 0 < ε) (K : ℝ) (hz : pdist C.metric x y = 0) :
    (C.net A hs he K).direct x y 0 := by
  let V := C.net A hs he K
  have hh (i : C.selected ε) : V.beta i x = V.beta i y := by
    have hu := h.jump i.val x y
    rw [hz,mul_zero] at hu
    have hxy := sub_eq_zero.mp (abs_nonpos_iff.mp hu)
    exact congrArg ((A.marking C.raw.left (C.raw.value i.val)).beta s ε K) hxy
  have hg : V.gamma x = V.gamma y := by simp only [Net.gamma,hh]
  exact ⟨by rw [show (C.net A hs he K).gamma x = _ from hg,sub_self,abs_zero],
    fun j => by rw [show (C.net A hs he K).beta j x = _ from hh j,sub_self,abs_zero]⟩

theorem Signs.zero_eta (h : C.Signs) (A : Family I X) (hs : 0 ≤ s) (hl : 0 < lam)
    (hb : 0 < b) (K : ℝ) (hz : pdist C.metric x y = 0) :
    pdist (C.eta A hs hl hb K) x y = 0 :=
  le_antisymm ((Net.direction_le _ _).mpr
    ⟨h.zero_net A hs _ K hz,h.zero_net A hs _ K hz⟩) (pdist_nn ..)

end KiwiLean.R412.Threshold.Chain

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] {N m M : ℕ} {b : ℝ}
  {aux : X → Prop} (S : Sheet X I B L E N)

def Tied (g : E → PseudoMetricSpace X) :=
  ∀ e x y, (S.ruler e).tied x y → pdist (g e) x y = 0

def Realizes :=
  ∀ g : E → PseudoMetricSpace X, S.Tied g → ∀ k : ℝ, 0 < k →
    ∃ H : LocalMetric S.atlas, ∀ x y p, p ∈ S.atlas.choices x y →
      H.chart.cost x y p = (S.parts x y p).cost g / k

variable {S} {J : S.Columns ↪ Fin m} {w : Fin m → ℝ}

theorem Valid.layer (h : S.Valid J w) (A : S.Discipline aux b) (ht : S.Realizes)
    (hb : 1 ≤ b) (hk : 0 < (S.K:ℝ)) (hm : 0 < M) (j : Fin (N+1))
    (hs : 0 < (S.scale j:ℝ)) :
    ∃ V : ChartLayer S.atlas S.steps S.D b S.K aux S.support S.labels
        (S.scale j) M ((S.coor J).σ w j),
      V.chain = (fun e => (h.directions j e).chain) ∧ V.table.parts = S.parts := by
  have hb' := zero_lt_one.trans_le hb
  have hl : 0 < lam M b := by unfold lam alpha; positivity
  let C := fun e => (h.directions j e).chain
  have hg : S.Tied (fun e => (C e).metric) :=
    fun e => (h.directions j e).dist.zero
  have hn : S.Tied (fun e => (C e).eta (S.labels.onSupport (S.support e)) hs.le hl hb' S.K) :=
    fun e x y hxy => (h.directions j e).signs.zero_eta _ _ _ _ _ (hg e x y hxy)
  obtain ⟨H,hH⟩ := ht _ hg 1 zero_lt_one
  obtain ⟨V,hV⟩ := ht _ hn b hb'
  have hr : H.LocalRows ((S.coor J).σ w j) :=
    Coupled.localRows (M := fun e => (C e).metric) (h.coupled j) hH
  exact ⟨⟨C,h.table A j,H,V,hb,hk,hs,hl,fun e => (h.directions j e).signs,
    fun e => (h.directions j e).payable,hr,hH,hV⟩,rfl,rfl⟩

end KiwiLean.R412.Adaptive.Sheet
