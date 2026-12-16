
import KiwiLean.R412.IntervalPoints

/-! A finite intrinsic interval graph attains the distance between old
vertices by an actual non-repeating edge visit. A general journey may
turn at arbitrary interior points, so first retain its paid endpoint
connections and only then minimize the finite family of edge supports. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

namespace Diagram

variable {V E Y : Type*} {H : Diagram V E} {w : E → ℝ}

theorem paid_sum_union_le (hw : ∀ e, 0≤w e) (A B : Finset E) :
    (∑ e ∈ A∪B,w e)≤(∑ e ∈ A,w e)+(∑ e ∈ B,w e) := by
  have eq : (∑ e ∈ A∪B,w e)+(∑ e ∈ A∩B,w e) =
      (∑ e ∈ A,w e)+(∑ e ∈ B,w e) := Finset.sum_union_inter
  have nn : 0≤∑ e∈A∩B,w e := Finset.sum_nonneg fun e _ => hw e
  linarith only [eq,nn]

theorem Tip.paid_edge {e : E} {s t : ℝ} {u v : V} (hs : H.Tip w e s u)
    (ht : H.Tip w e t v) (hw : 0≤w e) :
    ∃ B, H.Linked B u v ∧ (∑ f∈B,w f)≤|s-t| := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨∅,Linked.refl _,by simp⟩
  · exact ⟨{e},Linked.edge (mem_singleton_self _),by
      simp only [sum_singleton,zero_sub,abs_neg,abs_of_nonneg hw,le_refl]⟩
  · exact ⟨{e},(Linked.edge (mem_singleton_self e)).symm,by
      simp only [sum_singleton,sub_zero,abs_of_nonneg hw,le_refl]⟩
  · exact ⟨∅,Linked.refl _,by simp⟩

def PaidLink (H : Diagram V E) (w : E → ℝ) (e : E) (s : ℝ) (f : E) (t d : ℝ) : Prop :=
  (e=f ∧ |s-t|≤d) ∨ ∃ u v α β A,
    H.Tip w e α u ∧ H.Tip w f β v ∧ H.Linked A u v ∧
      |s-α|+(∑ g∈A,w g)+|t-β|≤d

namespace PaidLink

variable {e f g : E} {s t r a b d : ℝ}

theorem join (hp : H.PaidLink w e s f t a) (hq : H.PaidLink w f t g r b)
    (hw : ∀ k, 0≤w k) : H.PaidLink w e s g r (a+b) := by
  rcases hp with ⟨rfl,h₁⟩|⟨u,v,x,y,A,hx,hy,hc,h₁⟩ <;>
    rcases hq with ⟨rfl,h₂⟩|⟨v',z,y',j,B,hy',hj,hc',h₂⟩
  · exact .inl ⟨rfl,(abs_sub_le _ t _).trans (add_le_add h₁ h₂)⟩
  · exact .inr ⟨v',z,y',j,B,hy',hj,hc',by linarith only [abs_sub_le s t y',h₁,h₂]⟩
  · have ht := abs_sub_le r t y
    rw [abs_sub_comm r t] at ht
    exact .inr ⟨u,v,x,y,A,hx,hy,hc,by linarith only [ht,h₁,h₂]⟩
  have ht := abs_sub_le y t y'
  rw [abs_sub_comm y t] at ht
  obtain ⟨C,hC,pc⟩ := hy.paid_edge hy' (hw f)
  have hcA := hc.mono (show A⊆(A∪C)∪B from subset_union_left.trans subset_union_left)
  have hcC := hC.mono (show C⊆(A∪C)∪B from subset_union_right.trans subset_union_left)
  have hcB := hc'.mono (show B⊆(A∪C)∪B from subset_union_right)
  refine .inr ⟨u,z,x,j,(A∪C)∪B,hx,hj,hcA.trans (hcC.trans hcB),?_⟩
  linarith only [ht,pc,h₁,h₂,paid_sum_union_le hw A C,paid_sum_union_le hw (A∪C) B]

theorem of_tips (h : H.PaidLink w e s f t d) {u v : V}
    (hu : H.Tip w e s u) (hv : H.Tip w f t v) (hw : ∀ k, 0≤w k) :
    ∃ A, H.Linked A u v ∧ (∑ g∈A,w g)≤d := by
  rcases h with ⟨rfl,h⟩|⟨u',v',α,β,A,hα,hβ,hc,h⟩
  · obtain ⟨A,hA,hpay⟩ := hu.paid_edge hv (hw e)
    exact ⟨A,hA,hpay.trans h⟩
  obtain ⟨B,hB,payB⟩ := hu.paid_edge hα (hw e)
  obtain ⟨C,hC,payC⟩ := hβ.paid_edge hv (hw f)
  rw [abs_sub_comm β t] at payC
  refine ⟨(B∪A)∪C,?_,?_⟩
  · exact (hB.mono (show B⊆(B∪A)∪C from subset_union_left.trans subset_union_left)).trans
      ((hc.mono (show A⊆(B∪A)∪C from subset_union_right.trans subset_union_left)).trans
        (hC.mono subset_union_right))
  · linarith only [payB,payC,h,paid_sum_union_le hw B A,paid_sum_union_le hw (B∪A) C]

end PaidLink

variable {P : E → ℝ → Y}

theorem Aligned.eq_paidLink (A : H.Aligned w P) {e f : E} {s t : ℝ}
    (hs : s∈Set.Icc 0 (w e)) (ht : t∈Set.Icc 0 (w f)) (he : P e s=P f t) :
    H.PaidLink w e s f t 0 := by
  rcases A e s hs f t ht he with ⟨rfl,rfl⟩|⟨u,h₁,h₂⟩
  · exact .inl ⟨rfl,by simp⟩
  exact .inr ⟨u,u,s,t,∅,h₁,h₂,Linked.refl _,by simp⟩

theorem Aligned.paid_journey (A : H.Aligned w P)
    (hw : ∀ e, 0≤w e) (hc : ∀ y, ∃ e, ∃ s ∈ Set.Icc 0 (w e), y=P e s)
    {x y : Y} {d : ℝ} (h : Journey w P x y d) {e f : E} {s t : ℝ}
    (hs : s∈Set.Icc 0 (w e)) (ht : t∈Set.Icc 0 (w f)) (hx : x=P e s) (hy : y=P f t) :
    H.PaidLink w e s f t d := by
  induction h generalizing e f s t with
  | stay =>
    exact A.eq_paidLink hs ht (hx.symm.trans hy)
  | step g u v hu hv =>
    have h₀ : H.PaidLink w g u g v |u-v| := .inl ⟨rfl,le_rfl⟩
    have h₁ := (A.eq_paidLink hs hu hx.symm).join h₀ hw
    simpa only [zero_add,add_zero] using h₁.join (A.eq_paidLink hv ht hy) hw
  | @join x y z r l h₁ h₂ ih ih' =>
    obtain ⟨g,u,hu,he⟩ := hc y
    exact (ih hs hu hx he).join (ih' hu ht he hy) hw

theorem Intrinsic.vertex_cost_of_journey [MetricSpace Y] [Fintype E] [Nonempty E]
    {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p) (hH : H.Whole) {u v : V} {d : ℝ}
    (h : Journey O.length O.atPos (p u) (p v) d) :
    ∃ S, H.Linked S u v ∧ (∑ e∈S,O.length e)≤d := by
  have vertex (x : V) : ∃ e s, s∈Set.Icc 0 (O.length e) ∧ H.Tip O.length e s x ∧ p x=O.atPos e s := by
    obtain ⟨e,he|he⟩ := hH.incident x
    · exact ⟨e,0,⟨le_rfl,(A.positive e).le⟩,.inl ⟨rfl,he⟩,(A.at_tip (.inl ⟨rfl,he⟩)).symm⟩
    · exact ⟨e,O.length e,⟨(A.positive e).le,le_rfl⟩,.inr ⟨rfl,he⟩,
        (A.at_tip (.inr ⟨rfl,he⟩)).symm⟩
  obtain ⟨e,s,hs,hu,hu'⟩ := vertex u
  obtain ⟨f,t,ht,hv,hv'⟩ := vertex v
  exact (A.aligned.paid_journey (fun e => (A.positive e).le) O.cover h hs ht hu' hv').of_tips
    hu hv (fun e => (A.positive e).le)

theorem Intrinsic.vertex_visits [MetricSpace Y] [Fintype E] [Nonempty E]
    {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p) (hH : H.Whole) (u v : V) :
    ∃ S, H.Visits S u v ∧ (∑ e∈S,O.length e)=dist (p u) (p v) := by
  classical
  let Q := (univ : Finset E).powerset.filter (fun S => H.Linked S u v)
  have memQ (S : Finset E) (h : H.Linked S u v) : S∈Q :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image Q (fun S => ∑ e∈S,O.length e) ⟨_,memQ _ (hH u v)⟩
  have price : (∑ e∈S,O.length e)≤dist (p u) (p v) := by
    by_contra! h
    obtain ⟨d,hd,hj⟩ := A.approx _ _ _ h
    obtain ⟨T,hT,hp⟩ := A.vertex_cost_of_journey hH hj
    exact (hd.trans_le ((hmin T (memQ T hT)).trans hp)).false
  obtain ⟨T,hT,hpath⟩ := (mem_filter.mp hS).2.route
  have hpay : (∑ e∈T,O.length e)≤dist (p u) (p v) :=
    (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => (A.positive _).le)).trans price
  refine ⟨T,hpath,hpay.antisymm (hpath.bound p O.length ?_)⟩
  intro e _
  rw [← A.start e,← A.finish e]
  have h := lipschitzWith_iff_dist_le_mul.mp (O.lip e) 0 (O.length e)
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (A.positive e).le] using h

#print axioms Intrinsic.vertex_cost_of_journey
#print axioms Intrinsic.vertex_visits

end Diagram
end KiwiLean.R412.Routing

