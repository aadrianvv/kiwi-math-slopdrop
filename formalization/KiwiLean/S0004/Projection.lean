import KiwiLean.S0004.GreenChains

/-! S0004, §2: exact projection of an actual polygonal chain polytope to any
selection of its interior nodes. A coarse chain admits a concave Green extension.
Taking its pointwise minimum with the concave Green extension of the *full* ceiling
puts it below every omitted ceiling, without requiring any new bend calculation. -/
namespace KiwiLean.S0004

open Set
open scoped BigOperators

/-- Concavity stated as the cleared-denominator chord inequality on ordered triples. -/
def AboveChords (f : ℝ → ℝ) : Prop := ∀ {l m r : ℝ}, l < m → m < r →
  (r-m)*f l+(m-l)*f r ≤ (r-l)*f m

lemma AboveChords.pointMin {f g : ℝ → ℝ} (hf : AboveChords f) (hg : AboveChords g) :
    AboveChords (fun t => min (f t) (g t)) := by
  intro l m r hl hr
  change (r-m)*min (f l) (g l)+(m-l)*min (f r) (g r) ≤ (r-l)*min (f m) (g m)
  rcases le_total (f m) (g m) with h | h
  · rw [min_eq_left h]
    exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr hr.le))
      (mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr hl.le))).trans (hf hl hr)
  · rw [min_eq_right h]
    exact (add_le_add (mul_le_mul_of_nonneg_left (min_le_right ..) (sub_nonneg.mpr hr.le))
      (mul_le_mul_of_nonneg_left (min_le_right ..) (sub_nonneg.mpr hl.le))).trans (hg hl hr)

lemma green_eq_min_affine (a b t c : ℝ) (hab : a<b) : chainGreen a b t c =
    min ((t-a)*(b-c)/(b-a)) ((c-a)*(b-t)/(b-a)) := by
  rcases le_total t c with h | h
  · have H : (t-a)*(b-c)/(b-a) ≤ (c-a)*(b-t)/(b-a) := by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab.le)]
    simp [chainGreen,min_eq_left h,max_eq_right h,min_eq_left H]
  · have H : (c-a)*(b-t)/(b-a) ≤ (t-a)*(b-c)/(b-a) := by
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab.le)]
    simp [chainGreen,min_eq_right h,max_eq_left h,min_eq_right H]

lemma green_aboveChords (a b c : ℝ) (hab : a<b) : AboveChords (fun t => chainGreen a b t c) := by
  have h₁ : AboveChords (fun t => (t-a)*(b-c)/(b-a)) := by
    intro l m r hl hr
    exact le_of_eq (by ring)
  have h₂ : AboveChords (fun t => (c-a)*(b-t)/(b-a)) := by
    intro l m r hl hr
    exact le_of_eq (by ring)
  intro l m r hl hr
  simpa only [green_eq_min_affine a b _ c hab] using (h₁.pointMin h₂ hl hr)

lemma AboveChords.interior_nonneg {f : ℝ → ℝ} (hf : AboveChords f)
    {a t b : ℝ} (hl : a<t) (hr : t<b) (ha : f a=0) (hb : f b=0) : 0 ≤ f t := by
  have H := hf hl hr
  rw [ha,hb,mul_zero,mul_zero,add_zero] at H
  exact (mul_nonneg_iff_of_pos_left (sub_pos.mpr (hl.trans hr))).mp H

variable {m k : ℕ}

lemma sumTents_aboveChords (x : ℕ → ℝ) (hx : StrictMono x) (d : Fin m → ℝ)
    (hd : ∀ j, 0 ≤ d j) : AboveChords (fun t =>
      ∑ j : Fin m, chainGreen (x 0) (x (m+1)) t (x (j.val+1))*d j) := by
  intro l M r hl hr
  let g (t : ℝ) (j : Fin m) := chainGreen (x 0) (x (m+1)) t (x (j.val+1))
  have h (j : Fin m) := mul_le_mul_of_nonneg_right
    ((green_aboveChords (x 0) (x (m+1)) (x (j.val+1)) (hx (by omega))) hl hr) (hd j)
  change (r-M)*(∑ j, g l j*d j)+(M-l)*(∑ j, g r j*d j) ≤ (r-l)*(∑ j, g M j*d j)
  calc
    _ = ∑ j, ((r-M)*g l j+(M-l)*g r j)*d j := by
      simp only [Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
    _ ≤ ∑ j, ((r-l)*g M j)*d j := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp only [Finset.mul_sum,mul_assoc]

/-- A nonnegative concave polygonal chain has a globally concave extension
agreeing at all knots and at both prescribed zero endpoints. -/
lemma exists_aboveChords_extension (x : ℕ → ℝ) (hx : StrictMono x) (y : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ y i) (hy : ConcaveChain x y) :
    ∃ f : ℝ → ℝ, AboveChords f ∧ f (x 0)=0 ∧ f (x (m+1))=0 ∧
      ∀ i : Fin m, f (x (i.val+1))=y i := by
  cases m with
  | zero =>
    refine ⟨fun _ => 0,?_,rfl,rfl,fun i => Fin.elim0 i⟩
    intro l M r hl hr
    simp
  | succ n =>
    have hp : y ∈ PolygonalPoly x y := ⟨fun i => ⟨hn i,le_rfl⟩,hy⟩
    rw [← greenHeightSet_eq_polygonalPoly n x hx y] at hp
    obtain ⟨d,hd,he⟩ := hp
    refine ⟨fun t => ∑ j : Fin (n+1), chainGreen (x 0) (x (n+2)) t (x (j.val+1))*d j,
      sumTents_aboveChords x hx d hd.1,tentOrd_left x hx d,tentOrd_right x hx d,?_⟩
    intro i
    exact congrFun he i

lemma AboveChords.sample_chain {f : ℝ → ℝ} (hf : AboveChords f) (x : ℕ → ℝ)
    (hx : StrictMono x) (ha : f (x 0)=0) (hb : f (x (m+1))=0) :
    ConcaveChain x (fun i : Fin m => f (x (i.val+1))) := by
  intro i
  have hp : prevHeight (fun i : Fin m => f (x (i.val+1))) i = f (x i.val) := by
    unfold prevHeight
    split
    next h =>
      change f (x (i.val-1+1))=f (x i.val)
      rw [show i.val-1+1=i.val by omega]
    next h => rw [show i.val=0 by omega,ha]
  have hq : nextHeight (fun i : Fin m => f (x (i.val+1))) i = f (x (i.val+2)) := by
    unfold nextHeight
    split
    next h => rfl
    next h => rw [show i.val+2=m+1 by omega,hb]
  rw [hp,hq]
  exact hf (hx (by omega)) (hx (by omega))

/-- Manuscript §2 projection, including the empty projection. The coarse
positions `x'` may select any ordered subset of the full interior positions. -/
theorem polygonalPoly_project (x x' : ℕ → ℝ) (hx : StrictMono x) (hx' : StrictMono x')
    (ρ : Fin k → Fin m) (ha : x' 0=x 0) (hb : x' (k+1)=x (m+1))
    (hsite : ∀ i : Fin k, x' (i.val+1)=x ((ρ i).val+1)) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) (hU : ConcaveChain x U) :
    (fun y : Fin m → ℝ => fun i => y (ρ i)) '' PolygonalPoly x U =
      PolygonalPoly x' (fun i => U (ρ i)) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨f,hf,hfa,hfb,hs⟩ := exists_aboveChords_extension x hx y (fun i => (hy.1 i).1) hy.2
    refine ⟨fun i => hy.1 (ρ i),?_⟩
    have he : (fun i : Fin k => f (x' (i.val+1))) = (fun i => y (ρ i)) :=
      funext fun i => (congrArg f (hsite i)).trans (hs (ρ i))
    change ConcaveChain x' (fun i => y (ρ i))
    rw [← he]
    exact hf.sample_chain x' hx' (ha ▸ hfa) (hb ▸ hfb)
  · intro hz
    obtain ⟨f,hf,hfa,hfb,hs⟩ := exists_aboveChords_extension x' hx' z (fun i => (hz.1 i).1) hz.2
    obtain ⟨g,hg,hga,hgb,hceil⟩ := exists_aboveChords_extension x hx U hU₀ hU
    let F (t : ℝ) := min (f t) (g t)
    have hF : AboveChords F := hf.pointMin hg
    have hFa : F (x 0)=0 := by simp [F,← ha,hfa,ha ▸ hga]
    have hFb : F (x (m+1))=0 := by simp [F,← hb,hfb,hb ▸ hgb]
    refine ⟨fun i => F (x (i.val+1)),⟨fun i => ⟨?_,?_⟩,hF.sample_chain x hx hFa hFb⟩,?_⟩
    · exact hF.interior_nonneg (hx (by omega)) (hx (by omega)) hFa hFb
    · exact (min_le_right (f _) (g _)).trans (hceil i).le
    · funext i
      change min (f (x ((ρ i).val+1))) (g (x ((ρ i).val+1))) = z i
      rw [hceil,← hsite,hs]
      exact min_eq_left (hz.1 i).2

end KiwiLean.S0004
