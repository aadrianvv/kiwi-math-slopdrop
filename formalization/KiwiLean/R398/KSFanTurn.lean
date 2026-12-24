import KiwiLean.R398.PeelClosedLift
import KiwiLean.R398.CardySCPhase

/-!
# Argument increments along the sides of a square

The argument increment is independent of the chosen continuous
logarithm and unchanged by constant nonzero multiplication. For a
nonvanishing map on the square, its four increments sum to zero.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan

open Set Metric Real Cardy Boundary
open scoped Topology
noncomputable section

abbrev seg := Icc (0:ℝ) 1

theorem at_zero : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
theorem at_one : (1:ℝ) ∈ seg := ⟨zero_le_one,le_rfl⟩

def Turn (f : ℝ → ℂ) (a : ℝ) : Prop :=
  ∃ g : ℝ → ℂ, ContinuousOn g seg ∧ (∀ t ∈ seg, Complex.exp (g t) = f t) ∧
    (g 1).im - (g 0).im = a

variable {f g : ℝ → ℂ} {a b c : ℝ}

theorem Turn.unique (h : Turn f a) (k : Turn f b) : a = b := by
  obtain ⟨u,cu,eu,rfl⟩ := h
  obtain ⟨v,cv,ev,rfl⟩ := k
  have disc : IsDiscrete (Complex.exp ⁻¹' ({1} : Set ℂ)) :=
    isDiscrete_iff_discreteTopology.mpr
      (Complex.isCoveringMapOn_exp (1:ℂ) (by simp)).discreteTopology_fiber
  have sub : (fun t => u t - v t) '' seg ⊆ Complex.exp ⁻¹' ({1} : Set ℂ) := by
    rintro _ ⟨t,ht,rfl⟩
    change Complex.exp (u t - v t) = 1
    rw [Complex.exp_sub,eu t ht,← ev t ht,div_self (Complex.exp_ne_zero _)]
  have eq := (isPreconnected_Icc.image _ (cu.sub cv)).isDiscrete_iff_subsingleton.mp (disc.mono sub)
  have im := congrArg Complex.im (show u 0 - v 0 = u 1 - v 1 from
    eq ⟨0,at_zero,rfl⟩ ⟨1,at_one,rfl⟩)
  simp only [Complex.sub_im] at im
  linarith

theorem Turn.scale (h : Turn f a) {z : ℂ} (nz : z ≠ 0) (eq : ∀ t ∈ seg, g t = z*f t) :
    Turn g a := by
  obtain ⟨u,cu,eu,rfl⟩ := h
  refine ⟨fun t => Complex.log z + u t,continuousOn_const.add cu,?_,?_⟩
  · intro t ht
    rw [eq t ht,Complex.exp_add,Complex.exp_log nz,eu t ht]
  simp only [Complex.add_im];ring

theorem Turn.replace (h : Turn f a) (eq : ∀ t ∈ seg, g t = f t) : Turn g a :=
  h.scale one_ne_zero (by simpa only [one_mul] using eq)

theorem principal (h : ContinuousOn f seg) (slit : ∀ t ∈ seg, f t ∈ Complex.slitPlane) :
    Turn f ((f 1).arg - (f 0).arg) :=
  ⟨_,h.clog slit,fun t ht => Complex.exp_log (Complex.slitPlane_ne_zero (slit t ht)),by
    rw [Complex.log_im,Complex.log_im]⟩

def clip (t : ℝ) := max 0 (min 1 t)

theorem clip_mem (t : ℝ) : clip t ∈ seg :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_eq {t : ℝ} (h : t ∈ seg) : clip t = t := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

variable {H : ℝ × ℝ → ℂ}

theorem square_lift (h : ContinuousOn H (seg ×ˢ seg)) (nz : ∀ p ∈ seg ×ˢ seg, H p ≠ 0) :
    ∃ G : ℝ × ℝ → ℂ, Continuous G ∧ ∀ p ∈ seg ×ˢ seg, Complex.exp (G p) = H p := by
  let k := fun p : ℝ × ℝ => (clip p.1,clip p.2)
  have range (p) : k p ∈ seg ×ˢ seg := ⟨clip_mem _,clip_mem _⟩
  have c := h.comp_continuous (f := k) (by unfold k clip;fun_prop) range
  have simple : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    let _ := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
    change SimplyConnectedSpace (univ : Set (ℝ × ℝ))
    infer_instance
  obtain ⟨G,cc,eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_univ
    c.continuousOn (by rintro ⟨p,_,e⟩;exact nz _ (range p) e)
  refine ⟨G,continuousOn_univ.mp cc,?_⟩
  intro p hp
  have e : Complex.exp (G p) = H (k p) := eq (mem_univ p)
  simpa only [k,clip_eq hp.1,clip_eq hp.2] using e

theorem turn_exists (h : ContinuousOn f seg) (nz : ∀ t ∈ seg, f t ≠ 0) :
    ∃ a : ℝ, Turn f a := by
  obtain ⟨G,c,eq⟩ := square_lift (H := fun p => f p.1)
    (h.comp continuousOn_fst fun _ hp => hp.1) (fun _ hp => nz _ hp.1)
  exact ⟨_,fun t => G (t,0),(c.comp (continuous_id.prodMk continuous_const)).continuousOn,
    fun t ht => eq (t,0) ⟨ht,at_zero⟩,rfl⟩

theorem square_turn (h : ContinuousOn H (seg ×ˢ seg)) (nz : ∀ p ∈ seg ×ˢ seg, H p ≠ 0)
    (bot : Turn (fun r => H (r,0)) a) (l : Turn (fun t => H (0,t)) b)
    (r : Turn (fun t => H (1,t)) c) : Turn (fun r => H (r,1)) (a+c-b) := by
  obtain ⟨G,k,eq⟩ := square_lift h nz
  have along {y} (hy : y ∈ seg) :
      Turn (fun t => H (t,y)) ((G (1,y)).im - (G (0,y)).im) :=
    ⟨fun t => G (t,y),(k.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun t ht => eq (t,y) ⟨ht,hy⟩,rfl⟩
  have up {x} (hx : x ∈ seg) :
      Turn (fun t => H (x,t)) ((G (x,1)).im - (G (x,0)).im) :=
    ⟨fun t => G (x,t),(k.comp (continuous_const.prodMk continuous_id)).continuousOn,
      fun t ht => eq (x,t) ⟨hx,ht⟩,rfl⟩
  rw [bot.unique (along at_zero),l.unique (up at_zero),r.unique (up at_one)]
  convert along at_one using 1
  ring

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan
