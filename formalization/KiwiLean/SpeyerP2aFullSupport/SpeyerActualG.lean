module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerChartIndependence
public import KiwiLean.SpeyerP2aFullSupport.SpeyerComponents
public import KiwiLean.SpeyerP2aFullSupport.SpeyerGNormalization

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical
variable {E : Type*} [Finite E]

noncomputable def standardCharacters (n : ℕ) (i : Fin n) : ℝˣ :=
  Units.mk0 ((i.val : ℝ)+1) (by positivity)

theorem standardCharacters_injective (n : ℕ) : Function.Injective (standardCharacters n) := by
  intro i j H
  have K := congrArg (fun x : ℝˣ => (x:ℝ)) H
  change (i.val:ℝ)+1 = (j.val:ℝ)+1 at K
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ) = (j.val:ℝ) by linarith)

theorem ground_chart_exists (M : Matroid E) (n : ℕ) (h : M.E.ncard=n+2) :
    ∃ f : Fin (n+2) → E, Function.Injective f ∧ Set.range f=M.E := by
  have ne : M.E.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty] at h
    omega
  obtain ⟨e,he⟩ := ne
  obtain ⟨f,hf,hF,_⟩ := enumerate_ground_from_mark M he n h
  exact ⟨f,hf,hF⟩

noncomputable def actualH (M : Matroid E) : ℝ[X] :=
  if h : 2≤M.E.ncard then
    let n := M.E.ncard-2
    let f := Classical.choose (ground_chart_exists M n (by dsimp [n]; omega))
    classicalHPoly (M.comap f) (fun i => (standardCharacters (n+2) i : ℝ))
  else 0

def cleanGround (M : Matroid E) : Prop :=
  ∀ i∈M.E, M.IsNonloop i ∧ ¬M.IsColoop i

noncomputable def actualG (M : Matroid E) : ℝ[X] :=
  if M.E=∅ then 1
  else if cleanGround M then gFromH (circuitComponentCount M) (actualH M) else 0

theorem actualH_eq_chart (M : Matroid E) {n : ℕ} (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : Set.range f=M.E) (hc : cleanGround M)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) :
    actualH M = classicalHPoly (M.comap f) (fun i => (T i : ℝ)) := by
  have sz : M.E.ncard=n+2 := by rw [←hF,Set.ncard_range_of_injective hf,Nat.card_fin]
  unfold actualH
  rw [dite_eq_left (show 2≤M.E.ncard by omega)]
  let d := M.E.ncard-2
  have hd : n=d := by dsimp [d]; omega
  subst n
  let g := Classical.choose (ground_chart_exists M (M.E.ncard-2) (by omega))
  have hg := Classical.choose_spec (ground_chart_exists M (M.E.ncard-2) (by omega))
  change classicalHPoly (M.comap g) (fun i => (standardCharacters _ i : ℝ)) =
    classicalHPoly (M.comap f) (fun i => (T i : ℝ))
  exact classicalH_chart_independent M f g hf hg.1 hF hg.2
    (fun i hi => (hc i hi).1) (fun i hi => (hc i hi).2) T _ hT (standardCharacters_injective _)

theorem actualG_connected (M : Matroid E) (hM : CircuitConnected M)
    (hne : M.E.Nonempty) (hs : 1<M.E.ncard) : actualG M = gFromH 1 (actualH M) := by
  have hc : cleanGround M := fun i hi => connected_nonloop_and_noncoloop M hM hs hi
  rw [actualG,ite_eq_right hne.ne_empty,ite_eq_left hc,connected_component_count_one M hM hne]

theorem actualG_small_ground (M : Matroid E) (hs : M.E.ncard≤2) : (actualG M).coeff 2 = 0 := by
  by_cases h : M.E=∅
  · norm_num [actualG,h,coeff_one]
  · by_cases hc : cleanGround M
    · rw [actualG,ite_eq_right h,ite_eq_left hc,gFromH_coeff]
      by_cases hn : 2≤M.E.ncard
      · have he : M.E.ncard=0+2 := by omega
        obtain ⟨f,hf,hF⟩ := ground_chart_exists M 0 he
        have hN (i) : (M.comap f).IsNonloop i :=
          (chart_nonloop M f i).mpr (hc (f i) (hF ▸ Set.mem_range_self i)).1
        have hC (i) : ¬(M.comap f).IsColoop i :=
          (chart_coloop M f hf hF i).not.mpr (hc (f i) (hF ▸ Set.mem_range_self i)).2
        rw [actualH_eq_chart M f hf hF hc (standardCharacters 2) (standardCharacters_injective 2),
          two_point_HPoly _ (chart_ground M f hF) hN hC _ (standardCharacters_injective 2)]
        norm_num [coeff_X]
      · simp [actualH,hn]
    · simp [actualG,h,hc]

theorem actualG_FSSDiagonal : FSSDiagonal (actualG (E:=E)) := by
  intro M hM n hn f hf hF z hz
  have hcard : M.E.ncard=n+1 := by rw [←hF,Set.ncard_range_of_injective hf,Nat.card_fin]
  have hne : M.E.Nonempty := ⟨f 0,hF ▸ Set.mem_range_self 0⟩
  have hc : cleanGround M := fun i hi => connected_nonloop_and_noncoloop M hM (by omega) hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [actualG_connected M hM hne (by omega),gFromH_connected_coeff_two]
  rw [actualH_eq_chart M f hf hF hc (standardCharacters (k+2)) (standardCharacters_injective (k+2))]
  exact actual_chart_quadratic M f hf hF
    (fun i => (hc (f i) (hF ▸ Set.mem_range_self i)).1)
    (fun i => (hc (f i) (hF ▸ Set.mem_range_self i)).2) _ (standardCharacters_injective _) z hz

#print axioms actualG_FSSDiagonal
#print axioms actualG_small_ground
end KiwiLean.Speyer.Structure
