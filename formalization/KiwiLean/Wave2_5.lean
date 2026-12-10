import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.BitVec
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A counterexample to Cushing et al., Conjecture 1.9

Vertices are six-bit words. The low bit selects a vertex of the two-clique
over a five-cube vertex. Every generator is a legal XOR displacement.
-/
namespace KiwiLean.Wave2_5
open Finset SimpleGraph

abbrev V := Fin 64
private def shift (a b : V) : V := (BitVec.ofFin (w := 6) a ^^^ BitVec.ofFin b).toFin
private def steps : List V := [1,2,3,4,5,8,9,16,17,32,33]

private lemma comm (a b : V) : shift a b = shift b a := congrArg BitVec.toFin (BitVec.xor_comm ..)
private lemma assoc (a b c : V) : shift (shift a b) c = shift a (shift b c) :=
  congrArg BitVec.toFin (BitVec.xor_assoc ..)
private lemma cancel (a b : V) : shift a (shift a b) = b := by
  exact (show ∀ x y : V, shift x (shift x y) = y by decide +kernel) a b
private lemma zero_shift (a : V) : shift 0 a = a := by simp [shift]

def graph : SimpleGraph V where
  Adj a b := shift a b ∈ steps
  symm := ⟨fun a b h => comm a b ▸ h⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj := fun a b => inferInstanceAs (Decidable (shift a b ∈ steps))

private def height (v : V) : ℕ :=
  if v = 0 then 0 else max 1 ((BitVec.ofFin (w := 6) v >>> 1).cpop.toNat)

private lemma shorter (x y : V) (hne : x ≠ y) :
    ∃ z, graph.Adj x z ∧ height (shift z y) < height (shift x y) := by
  have H : ∀ v : V, v ≠ 0 → ∃ s ∈ steps, height (shift s v) < height v := by decide +kernel
  have hn : shift x y ≠ 0 := by
    intro h
    have := cancel x y
    rw [h,comm,zero_shift] at this
    exact hne this
  obtain ⟨s,hs,hh⟩ := H _ hn
  refine ⟨shift x s,?_,?_⟩
  · change shift x (shift x s) ∈ steps
    rwa [cancel]
  · rwa [comm x s, assoc]

private lemma short_walk (x y : V) : ∃ p : graph.Walk x y, p.length ≤ height (shift x y) := by
  by_cases h : x = y
  · subst y; exact ⟨.nil,Nat.zero_le _⟩
  · obtain ⟨z,hxz,hl⟩ := shorter x y h
    obtain ⟨w,hw⟩ := short_walk z y
    exact ⟨.cons hxz w,by simp; omega⟩
termination_by height (shift x y)

private lemma length_lower {x y : V} (w : graph.Walk x y) : height y ≤ height x + w.length := by
  have h : ∀ x y : V, graph.Adj x y → height y ≤ height x + 1 := by decide +kernel
  induction w with
  | nil => simp
  | cons adj w ih => have := h _ _ adj; simp; omega

private theorem connected : graph.Connected := by
  constructor
  intro x y
  exact ⟨(short_walk x y).choose⟩

private theorem diameter : graph.diam = 5 := by
  obtain ⟨x,y,h⟩ := graph.exists_dist_eq_diam
  obtain ⟨w,hw⟩ := short_walk x y
  have up := (graph.dist_le w).trans (hw.trans ((show ∀ v : V, height v ≤ 5 by decide +kernel) _))
  obtain ⟨p,hp⟩ := connected.exists_walk_length_eq_dist 0 62
  have lo := length_lower p
  change 5 ≤ 0 + p.length at lo
  rw [zero_add,hp] at lo
  exact Nat.le_antisymm (h ▸ up) (lo.trans (graph.dist_le_diam (graph.connected_iff_ediam_ne_top.mp connected)))

private theorem regular : graph.IsRegularOfDegree 11 := by
  intro x
  rw [degree,neighborFinset_eq_filter]
  revert x
  decide +kernel

/-- The normalized graph Laplacian. -/
noncomputable def lap (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ graph.neighborFinset x, (f y - f x)) / graph.degree x

noncomputable def gamma (f g : V → ℝ) (x : V) : ℝ :=
  (lap (fun y => f y * g y) x - f x * lap g x - g x * lap f x) / 2

noncomputable def gamma2 (f : V → ℝ) (x : V) : ℝ :=
  (lap (gamma f f) x - 2 * gamma f (lap f) x) / 2

private lemma sum_steps (f : V → ℝ) (x : V) :
    ∑ y ∈ graph.neighborFinset x, f y = (steps.map fun s => f (shift x s)).sum := by
  have he : graph.neighborFinset x = (steps.map (shift x)).toFinset := by
    ext y
    simp only [mem_neighborFinset, List.mem_toFinset,List.mem_map]
    constructor
    · intro h; exact ⟨shift x y,h,cancel _ _⟩
    · rintro ⟨s,hs,rfl⟩
      change shift x (shift x s) ∈ steps
      rwa [cancel]
  have hnodup : (steps.map (shift x)).Nodup :=
    (show steps.Nodup by decide).map (fun a b h => by simpa only [cancel] using congrArg (shift x) h)
  rw [he,List.sum_toFinset _ hnodup]
  simp [List.map_map,Function.comp_def]

private lemma lap_steps (f : V → ℝ) (x : V) :
    lap f x = (steps.map fun s => f (shift x s) - f x).sum / 11 := by
  simp only [lap,sum_steps,regular x,Nat.cast_ofNat]

private lemma lap_translate (f : V → ℝ) (x z : V) :
    lap (fun v => f (shift x v)) z = lap f (shift x z) := by
  simp only [lap_steps,assoc]

private lemma gamma_translate (f g : V → ℝ) (x z : V) :
    gamma (fun v => f (shift x v)) (fun v => g (shift x v)) z = gamma f g (shift x z) := by
  simp only [gamma,lap_translate]
  rw [← lap_translate (fun v => f v * g v)]

private def axes : List V := [2,4,8,16,32]
private def planes : List (V × V) :=
  [(2,4),(2,8),(2,16),(2,32),(4,8),(4,16),(4,32),(8,16),(8,32),(16,32)]

/-- Complete squares in the twenty second-sphere values first. In the
first sphere, split each two-vertex fiber into its mean and half-difference,
then split the five means around their common average. The remaining
two-dimensional form has coefficients 662, −960 and 380. -/
private noncomputable def certificate (f : V → ℝ) : ℝ :=
  let a := f 1 - f 0
  let mean (i : V) := (f i + f (shift i 1))/2 - f 0
  let diff (i : V) := (f i - f (shift i 1))/2
  let avg := (axes.map mean).sum / 5
  let residual (i j z : V) :=
    2*f z - f i - f (shift i 1) - f j - f (shift j 1) + 2*f 0
  24 * (planes.map fun (i,j) =>
    (residual i j (shift i j))^2 + (residual i j (shift (shift i j) 1))^2).sum +
    1036 * (axes.map fun i => (diff i)^2).sum +
    76 * (axes.map fun i => (mean i - avg)^2).sum +
    662 * (a - 240/331 * avg)^2 + (10580/331) * avg^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma certificate_identity (f : V → ℝ) :
    11616 * (gamma2 f 0 - 7/24 * gamma f f 0) = certificate f := by
  simp only [gamma2,gamma,lap_steps,steps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    certificate,axes,planes,zero_shift]
  ring!

private lemma certificate_nonneg (f : V → ℝ) : 0 ≤ certificate f := by
  simp only [certificate,axes,planes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  positivity

private lemma gamma2_translate (f : V → ℝ) (x z : V) :
    gamma2 (fun v => f (shift x v)) z = gamma2 f (shift x z) := by
  simp only [gamma2]
  have hg : gamma (fun v => f (shift x v)) (fun v => f (shift x v)) =
      fun v => gamma f f (shift x v) := funext (gamma_translate f f x)
  have hl : lap (fun v => f (shift x v)) = fun v => lap f (shift x v) :=
    funext (lap_translate f x)
  rw [hg,hl,lap_translate,gamma_translate]

/-- Every real test function satisfies the curvature-dimension inequality with
dimension infinity and curvature 7/24 at every vertex. -/
theorem curvature_dimension (x : V) (f : V → ℝ) : 7/24 * gamma f f x ≤ gamma2 f x := by
  let g (v : V) := f (shift x v)
  have h := certificate_nonneg g
  rw [← certificate_identity] at h
  dsimp only [g] at h
  rw [gamma2_translate,gamma_translate,comm x 0,zero_shift] at h
  linarith

/-- The best local lower curvature bound for the normalized Laplacian at infinity. -/
noncomputable def curvature (x : V) : ℝ :=
  sSup {K : ℝ | ∀ f, K * gamma f f x ≤ gamma2 f x}

private lemma delta_energy (x : V) :
    ∃ f : V → ℝ, 0 < gamma f f x := by
  let f (y : V) : ℝ := if y = x then 1 else 0
  have hx : f x = 1 := by simp [f]
  have hy (y) (h : y ∈ graph.neighborFinset x) : f y = 0 := by
    simp [f,(graph.mem_neighborFinset x y).mp h |>.ne.symm]
  have hl : lap f x = -1 := by
    unfold lap
    rw [sum_congr rfl (fun y h => by rw [hy y h,hx])]
    simp [regular x]
  have hsq : (fun y => f y * f y) = f := by funext y; simp [f]
  refine ⟨f,?_⟩
  rw [gamma,hsq,hl,hx]
  norm_num

/-- The finite connected 11-regular graph has diameter five, and its minimum
normalized Bakry–Émery curvature strictly exceeds 1/D + 1/L. -/
theorem conjecture_1_9_counterexample :
    Fintype.card V = 64 ∧ graph.Connected ∧ graph.IsRegularOfDegree 11 ∧ graph.diam = 5 ∧
    (1/11 + 1/(graph.diam : ℝ)) < ⨅ x : V, curvature x := by
  refine ⟨by decide,connected,regular,diameter,?_⟩
  rw [diameter]
  apply lt_of_lt_of_le (show (1/11 + 1/(5 : ℕ) : ℝ) < 7/24 by norm_num)
  apply le_ciInf
  intro x
  unfold curvature
  apply le_csSup (s := {K : ℝ | ∀ f, K * gamma f f x ≤ gamma2 f x}) _ (curvature_dimension x)
  obtain ⟨f,hf⟩ := delta_energy x
  refine ⟨gamma2 f x / gamma f f x,?_⟩
  intro K hK
  exact (le_div_iff₀ hf).mpr (hK f)

#print axioms curvature_dimension
#print axioms conjecture_1_9_counterexample

end KiwiLean.Wave2_5
