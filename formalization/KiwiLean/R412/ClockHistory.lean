import KiwiLean.R412.ProbeMetric
import KiwiLean.R412.CarrierTransport

/-!
# R412: the complete finite history of the clock procedure

The path at a cell is computed from its actual ancestors, including
the representative of its own cell. Only one padded cell per starting
point is needed in the small-ball test. No hypothesis about adaptive
choices being independent is made.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Parameters Threshold Adaptive

structure Clock (X I : Type*) (M N m : ℕ) where
  values : Point m
  coor : Coordinates X m
  vertices : List X
  data : PathData coor vertices N values
  labels : Family I X
  K : ℝ
  b : ℝ
  s : ℕ → ℝ
  profile : ℕ → PseudoMetricSpace X
  blocked : ℕ → Finset X

structure History (X : Type*) (M : ℕ) where
  tower : Tower X M
  colors : ℕ → Colors X (Cell X M) M
  previous : ℕ → PseudoMetricSpace X

namespace Clock

variable {X I : Type*} {M N m : ℕ} (C : Clock X I M N m)

def u (h : ℕ) := small M C.b (C.s h)
def v (h : ℕ) := width M C.b (C.s h)
def base (h : ℕ) (x y : X) := (C.values (C.coor.base h x y) : ℝ)
def extra (h i : ℕ) (z x y : X) := (C.values (C.coor.extra h i z x y) : ℝ)

def budget (f : X → X → ℝ) (B : ℝ) :=
  ∃ d : I → ℝ, (∀ i ∈ C.labels.labels, 0 ≤ d i) ∧
    (∀ i ∈ C.labels.labels, ∀ x ∈ C.labels.points i, ∀ y ∈ C.labels.points i, f x y ≤ d i) ∧
    ∑ i ∈ C.labels.labels, C.labels.mass i * d i ≤ B

structure Input : Prop where
  hm : 0 < M
  count : N+1 ≤ M
  hb : 1 ≤ C.b
  hb' : C.b ≤ M
  hk : 0 < C.K
  hs : ∀ i ≤ N, 0 < C.s i
  radix_eq : ∀ i < N, C.s i = radix M * C.s (i+1)
  base_pay : ∀ h ≤ N, C.budget (C.base h) (4*C.K*C.s 0/C.s h)
  extra_pay : ∀ h ≤ N, ∀ i < h, ∀ z, C.budget (C.extra h i z) (4*C.K*C.s i/C.s h)
  suppression : ∀ h ≤ N, ∀ x ∈ C.blocked h, ∀ y, alpha M/2 ≤ C.base h x y →
    4*C.v h ≤ pdist (C.profile h) x y

variable [Fintype X] [DecidableEq X] (W : History X M)

def level (h : ℕ) : Level X (Cell X M) where
  carriers := W.tower.cells h
  blocked := C.blocked h
  previous := W.previous h
  profile := C.profile h
  path t := C.data.path (W.tower.centres h t W.tower.fallback) h

@[instance_reducible] def delta (h : ℕ) : PseudoMetricSpace X :=
  (C.level W h).metric (W.colors h) C.labels W.tower.fallback (theta M C.b)
    (100*(C.K*radix M)/theta M C.b) (C.s h)

structure Complete : Prop where
  carriers : W.tower.valid (C.delta W) C.u N
  next : ∀ h < N, W.previous (h+1) = C.delta W h
  valid : ∀ h ≤ N, (C.level W h).valid (W.colors h) (C.v h) (alpha M)

def probe (j : Fin (N+1)) (x y : X) : Probe X N :=
  ⟨j,x,W.tower.centres j (W.tower.select j x) y⟩

def probes : List (Probe X N) :=
  (univ.toList : List (Fin (N+1) × X × X)).map fun p => probe W p.1 p.2.1 p.2.2

omit [DecidableEq X] in
theorem mem_probes (j : Fin (N+1)) (x y : X) : probe W j x y ∈ probes (N := N) W :=
  List.mem_map.mpr ⟨(j,x,y),mem_toList.mpr (mem_univ _),rfl⟩

omit [DecidableEq X] in
theorem probes_length :
    (probes (N := N) W).length = (N+1)*(Fintype.card X*Fintype.card X) := by
  simp [probes]

variable {C W} {h : ℕ}

omit [Fintype X] [DecidableEq X] in
theorem Input.scales (H : C.Input) (hh : h ≤ N) :
    Scales M (C.s h) (alpha M) (theta M C.b) (C.v h) (C.u h) :=
  local_scales H.hm H.hb (H.hs h hh)

theorem Input.flow (H : C.Input) (HW : C.Complete W) :
    W.tower.Flow (C.delta W) W.previous C.u N := by
  refine ⟨HW.carriers,fun _ hh => (H.scales hh).small_pos,HW.next,?_,?_⟩
  · intro i _ a b
    exact ((C.level W i).controls (W.colors i) C.labels W.tower.fallback
      (theta M C.b) (100*(C.K*radix M)/theta M C.b) (C.s i) a b).1
  · intro i hi
    have hc := H.scales hi
    have he := pad_ten H.hm H.hb H.hb' hc.level_pos.le
    rw [← H.radix_eq i hi] at he
    exact (show 2*C.u (i+1) ≤ 10*C.s (i+1) by linarith [hc.small_level,hc.level_pos]).trans he

theorem Input.payable (H : C.Input) (W : History X M) (hh : h ≤ N) :
    (C.level W h).payable C.labels (C.K*radix M) := by
  intro t
  cases h with
  | zero =>
    have hp := H.base_pay 0 hh
    rw [mul_div_cancel_right₀ _ (H.hs 0 hh).ne'] at hp
    obtain ⟨d,hd,hp,hk⟩ := hp
    refine ⟨d,hd,fun i hi x hx y hy => (C.data.path_base _ hh x y).trans (hp i hi x hx y hy),?_⟩
    have hm : (1:ℝ) ≤ M := by exact_mod_cast H.hm
    have hb : 1 ≤ radix M := one_le_pow₀ (by linarith : 1 ≤ 100000000*(M:ℝ))
    exact hk.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right H.hk.le hb) (by norm_num))
  | succ h =>
    let z := W.tower.centres (h+1) t W.tower.fallback h
    obtain ⟨d,hd,hp,hk⟩ := H.extra_pay (h+1) hh h (Nat.lt_succ_self h) z
    refine ⟨d,hd,fun i hi x hx y hy =>
      (C.data.path_extra _ hh (Nat.lt_succ_self h) x y).trans (hp i hi x hx y hy),?_⟩
    refine hk.trans (le_of_eq ?_)
    rw [H.radix_eq h (Nat.lt_of_succ_le hh)]
    have hs := H.hs _ hh
    field_simp

end Clock

end KiwiLean.R412.Bump
