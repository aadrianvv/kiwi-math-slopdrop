import KiwiLean.R412.RawColours

/-!
# R412: changing the true colour forces a seam payment

This argument runs on the original intrinsic graph. It does
not assume unique arcs, geodesic interpolation or attainment of
the distance infimum. Any finite journey changing colour pays
for reaching some actual seam mark.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {G : SimpleGraph X}
  {F : Interpolation G Y} {D : ℝ} {e : E} {x y : X}

variable {C : Type*} {S : Finset E} {J : ℝ} {R : H.Readout O p F D}

namespace Shades

variable (A : H.Shades S C) (M : ∀ l : Long S, R.Marks l.val J)

def point (y : Y) :=
  A.label M (O.cover y).choose (O.cover y).choose_spec.choose

def raw (x : X) := A.label M (R.edge x) (R.pos x)

theorem at_pos {s : ℝ} (hs : s ∈ Set.Icc 0 (O.length e)) :
    A.point M (O.atPos e s) = A.label M e s := by
  suffices hi : ∀ y, y = O.atPos e s → A.point M y = A.label M e s from hi _ rfl
  intro y he
  have hh := (O.cover y).choose_spec.choose_spec
  unfold point
  rcases R.target.aligned _ _ hh.1 _ _ hs (hh.2.symm.trans he) with
    ⟨h₁,h₂⟩|⟨u,h₁,h₂⟩
  · rw [h₂,h₁]
  rw [A.tip M h₁,A.tip M h₂]

theorem at_sample (x : X) : A.point M (F.send x) = A.raw M x := by
  rw [R.image,A.at_pos M (R.onEdge x)]
  rfl

theorem at_vertex [Fintype E] (hc : H.Whole) (u : V) :
    A.point M (p u) = .inl (A.paint u) := by
  obtain ⟨e,_,_,_⟩ := O.cover (p u)
  have : Nonempty E := ⟨e⟩
  obtain ⟨a,ha|ha⟩ := hc.incident u
  · rw [← ha,← R.target.start,A.at_pos M ⟨le_rfl,R.target.nn a⟩,A.left]
  rw [← ha,← R.target.finish,A.at_pos M ⟨R.target.nn a,le_rfl⟩,A.right]

theorem separates (l : Long S) {s t : ℝ} (hne : A.hue M l s ≠ A.hue M l t) :
    ∃ k, |s-R.pos ((M l).mark (Posts.throat k))| ≤ |s-t| := by
  by_contra! h
  have he (k : Fin 3) : s ≤ R.pos ((M l).mark (Posts.throat k)) ↔
      t ≤ R.pos ((M l).mark (Posts.throat k)) := by
    let a := R.pos ((M l).mark (Posts.throat k))
    have hb : |s-t| < |s-a| := h k
    change s ≤ a ↔ t ≤ a
    constructor
    · intro hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs)] at hb
      linarith [neg_le_abs (s-t)]
    intro ht
    by_contra! hs
    rw [abs_of_nonneg (sub_nonneg.mpr hs.le)] at hb
    linarith [le_abs_self (s-t)]
  have he₀ : s ≤ R.pos ((M l).mark 0) ↔ t ≤ R.pos ((M l).mark 0) := he 0
  have he₁ : s ≤ R.pos ((M l).mark 2) ↔ t ≤ R.pos ((M l).mark 2) := he 1
  have he₂ : s ≤ R.pos ((M l).mark 4) ↔ t ≤ R.pos ((M l).mark 4) := he 2
  exact hne (by simp only [hue,he₀,he₁,he₂])

theorem hit {x y : Y} {a : ℝ} (h : Journey O.length O.atPos x y a)
    (hne : A.point M x ≠ A.point M y) :
    ∃ l k, dist x (F.send ((M l).mark (Posts.throat k))) ≤ a := by
  induction h with
  | stay => exact (hne rfl).elim
  | step g s t hs ht =>
    rw [A.at_pos M hs,A.at_pos M ht] at hne
    by_cases hg : g ∈ S
    · rw [A.short M hg,A.short M hg] at hne
      exact (hne rfl).elim
    let l : Long S := ⟨g,hg⟩
    have hh : A.hue M l s ≠ A.hue M l t := by
      rw [← A.long M l,← A.long M l]
      exact hne
    obtain ⟨k,hk⟩ := A.separates M l hh
    refine ⟨l,k,?_⟩
    rw [(M l).at_mark]
    have hl := lipschitzWith_iff_dist_le_mul.mp (O.lip g) s (R.pos ((M l).mark (Posts.throat k)))
    rw [NNReal.coe_one,one_mul,Real.dist_eq] at hl
    exact hl.trans hk
  | @join x y z d b h₁ h₂ ih ih' =>
    by_cases hc : A.point M x = A.point M y
    · obtain ⟨l,k,hk⟩ := ih' (hc ▸ hne)
      exact ⟨l,k,(dist_triangle _ _ _).trans (add_le_add (Intrinsic.travel h₁) hk)⟩
    obtain ⟨l,k,hk⟩ := ih hc
    exact ⟨l,k,hk.trans (le_add_of_nonneg_right h₂.nn)⟩

theorem change {x y : Y} (h : dist x y ≤ 1) (hne : A.point M x ≠ A.point M y) :
    ∃ l k, dist (F.send ((M l).mark (Posts.throat k))) x ≤ 2 ∧
      dist (F.send ((M l).mark (Posts.throat k))) y ≤ 3 := by
  obtain ⟨a,ha,h₁⟩ := R.target.approx _ _ _ (h.trans_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨l,k,hk⟩ := A.hit M h₁ hne
  rw [dist_comm] at hk
  have hh := hk.trans ha.le
  exact ⟨l,k,hh,(dist_triangle _ _ _).trans
    ((add_le_add hh h).trans (by norm_num : (2:ℝ)+1 ≤ 3))⟩

end Shades
end Diagram
end KiwiLean.R412.Routing
