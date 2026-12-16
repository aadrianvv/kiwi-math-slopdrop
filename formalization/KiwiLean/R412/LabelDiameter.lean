import KiwiLean.R412.ClockMass

/-!
# R412: observed sizes, ball containment, and the first charge

Keep the outer size band for containment only. To assign a charge
we need merely a lower threshold r in the earlier metric. Follow
one realizing pair to its first crossing and use profile priority
on that pair; all other profile components can be ignored there.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold

variable {X I : Type*} {D : PseudoMetricSpace X} {F : Finset X} {r : ℝ} {a b : X}

def peak (F : Finset X) (f : X → ℝ) :=
  if h : F.Nonempty then F.sup' h f else 0

theorem le_peak (f : X → ℝ) (ha : a ∈ F) : f a ≤ peak F f := by
  rw [peak,dite_eq_left (show F.Nonempty from ⟨a,ha⟩)]
  exact le_sup' f ha

theorem peak_le (hr : 0 ≤ r) {f : X → ℝ} (h : ∀ a ∈ F, f a ≤ r) : peak F f ≤ r := by
  unfold peak
  split
  · exact sup'_le _ _ h
  · exact hr

theorem peak_witness (hr : 0 < r) {f : X → ℝ} (h : r ≤ peak F f) :
    ∃ a ∈ F, r ≤ f a := by
  unfold peak at h
  split at h
  · next hf =>
      obtain ⟨x,hx,he⟩ := F.exists_mem_eq_sup' hf f
      exact ⟨x,hx,h.trans he.le⟩
  · exact (hr.not_ge h).elim

def size (D : PseudoMetricSpace X) (F : Finset X) : ℝ :=
  max 1 (peak (F ×ˢ F) fun p => pdist D p.1 p.2)

theorem one_le_size (D : PseudoMetricSpace X) (F : Finset X) : 1 ≤ size D F := le_max_left ..

theorem le_size (D : PseudoMetricSpace X) (ha : a ∈ F) (hb : b ∈ F) :
    pdist D a b ≤ size D F :=
  (le_peak (F := F ×ˢ F) (a := (a,b)) (fun p : X × X => pdist D p.1 p.2) (mem_product.mpr ⟨ha,hb⟩)).trans (le_max_right ..)

theorem size_le (hr : 1 ≤ r) (h : ∀ x ∈ F, ∀ y ∈ F, pdist D x y ≤ r) :
    size D F ≤ r :=
  max_le hr (peak_le (zero_le_one.trans hr) fun _ hp =>
    h _ (mem_product.mp hp).1 _ (mem_product.mp hp).2)

theorem size_witness (hr : 1 < r) (h : r ≤ size D F) :
    ∃ x ∈ F, ∃ y ∈ F, r ≤ pdist D x y := by
  obtain ⟨⟨x,y⟩,hp,he⟩ := peak_witness (zero_lt_one.trans hr)
    ((le_max_iff.mp h).resolve_left hr.not_ge)
  exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,he⟩

namespace Clock

variable [Fintype X] [DecidableEq X] {M N m : ℕ} {C : Clock X I M N m}
  {W : History X M} {i : I} {S : Finset X} {z : I → X} {R t : ℝ}

omit [DecidableEq X] in
theorem Volume.contained (V : C.Volume z) (hi : i ∈ C.labels.labels) (ht : R ≤ t)
    (hz : pdist D a (z i) ≤ t) (hd : size D (C.labels.points i) < 2*R)
    (hb : b ∈ C.labels.points i) : pdist D a b ≤ 3*t := by
  have he := (le_size D (V.anchor i hi) hb).trans_lt hd
  linarith [pdist_tri D a (z i) b]

def profile_hit (C : Clock X I M N m) (h : ℕ) (r : ℝ) (i : I) :=
  ∃ x ∈ C.labels.points i, ∃ y ∈ C.labels.points i, r ≤ pdist (C.profile h) x y

theorem Complete.first_charge (HW : C.Complete W) (h0 : ∀ x y, pdist (W.previous 0) x y = 0)
    (hS : C.labels.points i ⊆ S) (hr : 1 < r)
    (hd : r ≤ size (C.delta W N) (C.labels.points i)) :
    ∃ j ≤ N, C.profile_hit j r i ∨ C.hit W j S r i := by
  obtain ⟨x,hx,y,hy,hw⟩ := size_witness hr hd
  have he : ∃ j, r ≤ pdist (C.delta W j) x y := ⟨N,hw⟩
  let j := Nat.find he
  refine ⟨j,Nat.find_min' he hw,?_⟩
  rcases le_or_gt r (pdist (C.profile j) x y) with hp|hp
  · exact .inl ⟨x,hx,y,hy,hp⟩
  right
  apply hit_of_priority hS hx hy (Nat.find_spec he) _ hp
  by_cases hj : j = 0
  · rw [show Nat.find he = 0 from hj,h0]
    exact zero_lt_one.trans hr
  have hh : j - 1 < N := by have : j ≤ N := Nat.find_min' he hw; omega
  have hl := Nat.find_min he (show j-1 < j by omega)
  rw [show Nat.find he = (j-1)+1 by change j = _; omega,HW.next _ hh]
  exact lt_of_not_ge hl

end Clock

end KiwiLean.R412.Bump
