module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualG
public import KiwiLean.SpeyerP2aFullSupport.SpeyerDualInvariant

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {E : Type*} [Finite E]

omit [Finite E] in
theorem cleanGround_dual {M : Matroid E} (h : cleanGround M) : cleanGround M✶ := by
  intro i hi
  have H := h i hi
  exact ⟨(M✶.not_isLoop_iff hi).mp (fun hl => H.2 (dual_isLoop_iff_isColoop.mp hl)),
    fun hc => (M.not_isLoop_iff hi).mpr H.1 (dual_isColoop_iff_isLoop.mp hc)⟩

omit [Finite E] in
theorem chart_dual {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (hf : Function.Injective f) (hF : Set.range f = M.E) :
    (M.comap f)✶ = M✶.comap f := by
  have hB : Set.BijOn f univ M.E := by
    refine ⟨fun i _ => hF ▸ Set.mem_range_self i,hf.injOn,?_⟩
    change M.E ⊆ f '' univ
    rw [image_univ,hF]
  have H := comapOn_dual_eq_of_bijOn hB
  have G : f ⁻¹' M.E = univ := by rw [←hF]; simp
  rw [←G,comapOn_preimage_eq] at H
  exact H.trans (comapOn_preimage_eq M✶ f)

theorem actualH_dual_clean (M : Matroid E) (hM : cleanGround M) (hcard : 2≤M.E.ncard) :
    actualH M✶ = actualH M := by
  let n := M.E.ncard-2
  obtain ⟨f,hf,hF⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  let T := standardCharacters (n+2)
  have hT : Function.Injective T := standardCharacters_injective _
  have hC (i) : ¬(M.comap f).IsColoop i := (chart_coloop M f hf hF i).not.mpr (hM (f i) (hF ▸ Set.mem_range_self i)).2
  have hN (i) : (M.comap f).IsNonloop i := (chart_nonloop M f i).mpr (hM (f i) (hF ▸ Set.mem_range_self i)).1
  rw [actualH_eq_chart M✶ f hf hF (cleanGround_dual hM) T hT,
    actualH_eq_chart M f hf hF hM (fun i => (T i)⁻¹) (inv_injective.comp hT),←chart_dual M f hf hF]
  exact classicalH_dual (M.comap f) (chart_ground M f hF) hN hC T hT

theorem actualG_dual_connected (M : Matroid E) (hM : CircuitConnected M) (hs : 2≤M.E.ncard) :
    actualG M✶ = actualG M := by
  have hMD : CircuitConnected M✶ :=
    (rankConnected_iff_circuitConnected M✶).mp ((rankConnected_dual_iff M).mpr
      ((rankConnected_iff_circuitConnected M).mpr hM))
  have ne : M.E.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  rw [actualG_connected M hM ne (by omega),actualG_connected M✶ hMD ne (by change 1<M.E.ncard; omega)]
  rw [actualH_dual_clean M (fun i hi => connected_nonloop_and_noncoloop M hM (by omega) hi) hs]

#print axioms actualG_dual_connected
end KiwiLean.Speyer.Structure
