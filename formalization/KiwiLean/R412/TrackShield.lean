import KiwiLean.R412.LocalZero

/-!
# R412: ruling out a foreign seam on short routes from a track

A boundary hop pins the old support direction at an auxiliary
gate. The corresponding track endpoint is in the same short
component. Traveling back to the track and along it to that
endpoint would visit an auxiliary too close to the crossing.
We use just the graph separation test at actual mixed-tag edges.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Markers

variable {X J I : Type*} {B L E : Type} [Fintype L] [Fintype X] [Fintype E]
  [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] {R : Scheme X J I B L E}
  {x y z : X} {l k : L} {e : E}
  (P : R.Tracks) (H : R.LocalTests) (U : R.Pins)

def Exterior (R : Scheme X J I B L E) :=
  ∀ x y, R.graph.Adj x y → R.atlas.tag x ≠ R.atlas.tag y →
    ∀ a, R.aux a → 13*(R.radius:ℝ) < gd R.graph x a

namespace Tracks

include P H U in
theorem aux_end (hx : x ∈ R.support e) :
    ∃ a ∈ (P.walk e).support, R.aux a ∧ R.atlas.tag a = R.atlas.tag x := by
  rcases H.situated e with ⟨l,_,hl,hr,hp⟩|⟨c,hc,hp⟩
  · rcases hp x hx with ht|ht
    · have he : (R.ruler e).left = R.atlas.gate l := hl
      refine ⟨_,(P.walk e).start_mem_support,?_,?_⟩ <;> rw [he]
      · exact U.gate l
      exact (R.atlas.gate_tag l).trans ht.symm
    have he : (R.ruler e).right = R.atlas.head l := hr
    refine ⟨_,(P.walk e).end_mem_support,?_,?_⟩ <;> rw [he]
    · exact U.gate (R.atlas.rev l)
    exact (R.atlas.head_tag l).trans ht.symm
  exact ⟨_,(P.walk e).start_mem_support,(P.start _ _ hc).1,((P.start _ _ hc).2).trans (hp x hx).symm⟩

private theorem walk_bound {X : Type*} {G : SimpleGraph X} (hg : G.Connected)
    (S : Finset X) (f : X → ℝ)
    (h : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → |f u-f v| ≤ 1) {a b : X} (p : G.Walk a b)
    (ha : a ∈ S) :
    |f a-f b| ≤ p.length ∨ ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧
      gd G a u ≤ p.length ∧ |f a-f u| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a v b hav p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_succ]
    by_cases hv : v ∈ S
    · have h₁ := h _ ha _ hv hav
      rcases ih hv with hr|⟨u,hu,w,hw,huw,hg',hr⟩
      · exact .inl (by linarith [abs_sub_le (f a) (f v) (f b)])
      exact .inr ⟨u,hu,w,hw,huw,by linarith [gd_tri hg a v u,gd_adj hav],
        by linarith [abs_sub_le (f a) (f v) (f u)]⟩
    exact .inr ⟨a,ha,v,hv,hav,by rw [gd_self]; positivity,by rw [sub_self,abs_zero]; positivity⟩

include P H U in
theorem short (K : R.Exterior) : P.Short := by
  intro e x y hx _ _ hd
  let f := (R.ruler e).ρ
  obtain ⟨p,hp⟩ := H.connected.exists_walk_length_eq_dist x y
  have hn : (p.length:ℝ) ≤ 6*R.radius := by rw [hp]; exact_mod_cast hd
  have ht (u : X) (hu : u ∈ R.support e) (v : X) (hv : v ∈ R.support e)
      (h : R.graph.Adj u v) : |f u-f v| ≤ 1 :=
    (H.coarse _ _ (H.edge_near h) e hu hv).trans_eq (gd_adj h)
  rcases walk_bound H.connected (R.support e) f ht p (P.supported _ _ hx) with
    h|⟨u,hu,v,hv,hadj,hd',hf⟩
  · rw [hp] at h; exact h
  obtain ⟨l,hl,hh⟩ := H.boundary_pin hu hv (H.edge_near hadj)
  obtain ⟨a,ha,ha',ha''⟩ := P.aux_end H U hu
  have hg := (R.atlas.gate_tag l).trans hl.1
  have hg' := H.same_support hg.symm hu
  have h₁ := P.gate_gap H hg' (P.supported _ _ ha) (U.gate l) ha' (hg.trans ha''.symm)
  have h₂ := H.tied_gap hh
  have h₃ : |f x-f a| ≤ 6*R.radius+21*R.D := by
    unfold f at *
    linarith [abs_sub_le ((R.ruler e).ρ x) ((R.ruler e).ρ u) ((R.ruler e).ρ a),
      abs_sub_le ((R.ruler e).ρ u) ((R.ruler e).ρ (R.atlas.gate l)) ((R.ruler e).ρ a)]
  have he := K u v hadj (fun h => hv (H.same_support h hu)) a ha'
  have h₄ := (P.speed H hx ha).trans h₃
  have h₅ : 21*(R.D:ℝ) ≤ R.radius := by
    rw [R.radius_eq]
    have h : (1:ℝ) ≤ R.Δ := by exact_mod_cast H.delta
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [gd_sym] at hd'
  exact (he.not_ge (by linarith [gd_tri H.connected u x a])).elim

end Tracks
end KiwiLean.R412.Routing.Scheme
