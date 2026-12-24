import KiwiLean.R412.RandomRestart

/-!
# R412: safety and probability of one adaptive restart

For a fixed rational witness an accepted cut reduces the squared
distance by more than twice the tolerance. This also proves that the
correction cannot exhaust its inner loop on any reachable transcript.
Hence every failure over a live prefix really is a failed random draw.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP.TrialKernel
open PrivateGrid

variable {Ω T : Type*} {m n b C j : ℕ} {K : TrialKernel Ω T m}
    {P : Point m → Prop} {lp : Point m → Point m} {w : Point m}
    {ok : Point m → T → Prop} {s : Progress T m} {t : T}
    (H : K.Sound P lp w ok n b C) (hs : K.InRange P w ok n b C s j)

include H hs

lemma Sound.progress (hj : j < outer m K.A) (hl : s.found = none) {u : Ω}
    (ht : K.draw s.x u = some t) :
    ∃ r, K.advance s t = some r ∧ K.InRange P w ok n b C r (j+1) := by
  rw [advance]
  cases he : K.inspect s.x t with
  | none => exact ⟨_,rfl,hs.accept H (H.pass _ hs.pos.feasible _ _ ht he)⟩
  | some a =>
    have hr : j*inner m K.A + inner m K.A ≤ total m K.A := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    obtain ⟨ha,hb⟩ := H.cut _ hs.pos.feasible _ _ he
    have hz := target_short (hs.pos.bits H.log (by omega)) hb
    obtain ⟨heq,hc,hpos⟩ := correct_charge H.log hs.pos hr hz
    obtain ⟨y,hy,_,hdecr⟩ :=
      H.log.oracle.restart H.log.dim H.log.bound hs.pos.feasible H.witness ha
    simp only [heq,hy,Option.map_some]
    refine ⟨_,rfl,⟨?_,?_,?_,fun _ h => by contradiction⟩⟩
    · rw [Nat.succ_mul]
      exact hpos y hy
    · simp only [Nat.succ_mul]
      exact (Nat.add_le_add hs.bill hc).trans_eq (by ring)
    intro _
    have hb' := hs.active hl
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem Sound.step_ok (hj : j < outer m K.A) (u : Ω) (r : Progress T m)
    (hr : K.step s j u = some r) : K.InRange P w ok n b C r (j+1) := by
  rw [step] at hr
  cases hh : s.found with
  | some t =>
    rw [hh] at hr
    obtain rfl := Option.some.inj hr
    exact hs.stay H hh
  | none =>
    rw [hh] at hr
    obtain ⟨t,ht,he⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨z,hz,hg⟩ := H.progress hs hj hh ht
    rw [he] at hz
    exact (Option.some.inj hz).symm ▸ hg

theorem Sound.failure [Fintype Ω] (hj : j < outer m K.A) :
    prob (fun u => K.step s j u = none) ≤ prob (fun u => K.draw s.x u = none) := by
  refine prob_mono fun u h => ?_
  cases hh : s.found with
  | some t => simp [step,hh] at h
  | none =>
    by_contra ht
    obtain ⟨t,he⟩ := Option.ne_none_iff_exists'.mp ht
    obtain ⟨r,hr,_⟩ := H.progress hs hj hh he
    simp [step,hh,he,hr] at h

#print axioms Sound.step_ok
#print axioms Sound.failure
end KiwiLean.R412.Adaptive.ExactLP.TrialKernel
