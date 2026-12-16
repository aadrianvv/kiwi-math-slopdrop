import KiwiLean.R412.BumpDensity
import KiwiLean.R412.ActiveCells

/-!
# R412: the exact key of a charged bump

In addition to the carrier, a key specifies its profile cell and
one inner partition (not one of that partition's individual bump
coordinates). The previous cost, profile cost and jump are tested
on the same pair in the label.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump.Clock
open Parameters

abbrev Key (X : Type*) (M : ℕ) := Cell X M × Cell X M × Fin M

variable {X I : Type*} [Fintype X] [DecidableEq X] {M N m : ℕ} (C : Clock X I M N m)
  (W : History X M)

def threshold := 100*(C.K*radix M)/theta M C.b

def patch (h : ℕ) (k : Key X M) :=
  (C.level W h).patch (W.colors h) k.1 k.2.1.1 k.2.1.2 k.2.2

def Charged (h : ℕ) (S : Finset X) (R : ℝ) (i : I) (k : Key X M) (l r f : X) :=
  l ∈ S ∧ r ∈ S ∧
  (C.patch W h k).Jump C.labels W.tower.fallback (theta M C.b) C.threshold (C.s h) R i f l r

def hit (h : ℕ) (S : Finset X) (R : ℝ) (i : I) :=
  ∃ k l r f, C.Charged W h S R i k l r f

variable {C W} {h : ℕ} {S : Finset X} {R t : ℝ} {i : I} {x l r f : X} {k : Key X M}

theorem hit_of_priority (hS : C.labels.points i ⊆ S)
    (hl : l ∈ C.labels.points i) (hr : r ∈ C.labels.points i)
    (hd : R ≤ pdist (C.delta W h) l r) (he : pdist (W.previous h) l r < R)
    (hp : pdist (C.profile h) l r < R) : C.hit W h S R i := by
  obtain ⟨⟨a,p,b,q,j⟩,hj⟩ := update_witness _ _ _ hd he hp
  rcases le_total 0
    ((C.level W h).bump (W.colors h) C.labels W.tower.fallback (theta M C.b) C.threshold
      (C.s h) (a,p,b,q,j) l -
     (C.level W h).bump (W.colors h) C.labels W.tower.fallback (theta M C.b) C.threshold
      (C.s h) (a,p,b,q,j) r) with hpos|hneg
  · rw [pdist_sym] at he hp
    refine ⟨(a,(p,b),q),r,l,j,hS hr,hS hl,hr,hl,he,hp,?_⟩
    exact hj.trans (abs_of_nonneg hpos).le
  · refine ⟨(a,(p,b),q),l,r,j,hS hl,hS hr,hl,hr,he,hp,?_⟩
    exact hj.trans ((abs_of_nonpos hneg).trans (neg_sub ..)).le

omit [DecidableEq X] in
theorem cell_eq {T : Tower X M} {p : Cell X M} (hx : x ∈ T.cells h p) :
    T.color h p.1 x = p.2 := (mem_filter.mp hx).2

omit [DecidableEq X] in
theorem patch_mem {L : Level X (Cell X M)} {c : Colors X (Cell X M) M}
    {a : Cell X M} {i p : Fin M} {b : X} (hx : x ∈ (L.patch c a i b p).inside) :
    x ∈ L.carriers a ∧ c.outer i x = b := by
  obtain ⟨hl,hr⟩ := mem_inter.mp hx
  exact ⟨hl,(mem_filter.mp hr).2⟩

theorem Charged.mem (J : C.Charged W h S R i k l r f) (H : C.Input)
    (hh : h ≤ N) (hR : 0 < R) : l ∈ W.tower.cells h k.1 ∧ (W.colors h).outer k.2.1.1 l = k.2.1.2 := by
  have hc := H.scales hh
  exact patch_mem (J.2.2.inside hc.theta_pos.le hc.level_pos.le hR).1

theorem Charged.active_key (J : C.Charged W h S R i k l r f) (H : C.Input)
    (hh : h ≤ N) (hR : 0 < R) :
    k ∈ active (W.tower.color h) S ×ˢ active (W.colors h).outer S ×ˢ (univ : Finset (Fin M)) := by
  obtain ⟨hc,hp⟩ := J.mem H hh hR
  have ha := mem_active (c := W.tower.color h) J.1 k.1.1
  have hb := mem_active (c := (W.colors h).outer) J.1 k.2.1.1
  rw [cell_eq hc] at ha
  rw [hp] at hb
  exact mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,mem_univ _⟩⟩

theorem Charged.ancestor_key (J : C.Charged W h S R i k l r f) (H : C.Input)
    (HW : C.Complete W) (hh : h ≤ N) (hR : 0 < R) {j : ℕ} (hj : j ≤ h) :
    W.tower.ancestor h k.1 j ∈ active (W.tower.color j) S := by
  have he := (H.flow HW).ancestor_mem hh (J.mem H hh hR).1 hj
  have ha := mem_active (c := W.tower.color j) J.1 (W.tower.ancestor h k.1 j).1
  rw [cell_eq he] at ha
  exact ha

theorem Complete.patch_span (HW : C.Complete W) (hh : h ≤ N)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (k : Key X M)
    (j : X) (a : X) (ha : a ∈ S) (b : X) (hb' : b ∈ S) :
    |(C.patch W h k).value C.labels W.tower.fallback (theta M C.b) C.threshold (C.s h) j a -
     (C.patch W h k).value C.labels W.tower.fallback (theta M C.b) C.threshold (C.s h) j b| ≤ 6*t := by
  have ht := pdist_tri (C.delta W N) a x b
  rw [pdist_sym _ a x] at ht
  exact (((C.level W h).controls (W.colors h) C.labels W.tower.fallback (theta M C.b)
    C.threshold (C.s h) a b).2.2 (k.1,k.2.1.1,k.2.1.2,k.2.2,j)).trans
      ((HW.dominated hh a b).trans (by linarith [hb a ha,hb b hb']))

end KiwiLean.R412.Bump.Clock
