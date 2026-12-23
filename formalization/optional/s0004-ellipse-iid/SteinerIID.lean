import PhysicalIntegral
import S0004SteinerFibre

/-! Composition with the conditional AF inequality gives true Steiner
monotonicity for the iid sample, not a surrogate profile. The finite-dimensional AF comparison below is applied directly to its actual endpoint integral. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {m : ℕ}

private def extendKnots (x : Fin (m+2)→ℝ) (i : ℕ) : ℝ :=
  if h:i<m+2 then x ⟨i,h⟩ else x (Fin.last (m+1))+((i-(m+1):ℕ):ℝ)

private lemma extendKnots_strict (x : Fin (m+2)→ℝ) (hx : StrictMono x) : StrictMono (extendKnots x) := by
  apply strictMono_nat_of_lt_succ; intro i
  by_cases hk : i+1<m+2
  · have hi : i<m+2 := by omega
    rw [extendKnots,extendKnots,dite_eq_left hi,dite_eq_left hk]
    exact hx (show (⟨i,hi⟩ : Fin (m+2))<⟨i+1,hk⟩ by exact Nat.lt_succ_self _)
  · by_cases hi : i<m+2
    · have h : i=m+1 := by omega
      subst i
      simp only [extendKnots,dite_eq_left hi,dite_eq_right hk]
      change x (Fin.last (m+1))<x (Fin.last (m+1))+(((m+1+1)-(m+1):ℕ):ℝ)
      simp
    · simp only [extendKnots,dite_eq_right hi,dite_eq_right hk,add_lt_add_iff_left]
      exact_mod_cast (show i-(m+1) < i+1-(m+1) by omega)

@[simp] private lemma extendKnots_absc (x : Fin (m+2)→ℝ) : absc m (extendKnots x)=x := by
  funext i; simp [absc,extendKnots,i.isLt]

/-- At every (not merely almost every) sorted abscissa tuple the actual
vertical convex-event mass is dominated by its centered-chord counterpart. -/
theorem labelledFibre_steiner {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) (x : Fin (m+2)→ℝ) (hx : StrictMono x) :
    volume (labelledFibre (slab D H J t) x) ≤ volume (labelledFibre (slab D H J 0) x) := by
  classical
  by_cases hv : ∀ i, x i∈D
  · let z := extendKnots x
    have hz : StrictMono z := extendKnots_strict x hx
    have eq : absc m z=x := extendKnots_absc x
    have hzD : ∀i,absc m z i∈D := by simpa [eq] using hv
    have hlocal : Icc (z 0) (z (m+1))⊆D := hd.ordConnected.out
      (show z 0∈D from hzD 0) (show z (m+1)∈D from hzD (Fin.last (m+1)))
    have hh := hH.subset hlocal (convex_Icc ..)
    have jj := hJ.subset hlocal (convex_Icc ..)
    rw [←eq,labelledFibre_eq_endpointAverage z hz D hzD H J (slab_measurable hD hHm hJm t) hh jj ht,
      labelledFibre_eq_endpointAverage z hz D hzD H J (slab_measurable hD hHm hJm 0) hh jj (by constructor <;> norm_num)]
    exact ENNReal.ofReal_le_ofReal (conditional_steiner_fibre z hz H J hm hh jj ht)
  · obtain ⟨i,hi⟩ := not_forall.mp hv
    have empty : labelledFibre (slab D H J t) x=∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun z hz => hi (hz.1 i).1)
    rw [empty,measure_empty]; exact bot_le

/-- Finite-n directional comparison. Both sides are the actual law of
n=m+2 *independent uniform planar samples*. The same area factor and n!
were computed, not assumed, in polygonProb_ordered and slab_area_eq. -/
theorem iid_steiner {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) (h0 : volume (slab D H J 0)≠0)
    (hfin : volume (slab D H J 0)≠⊤) :
    polygonProb (m+2) (slab D H J t) ≤ polygonProb (m+2) (slab D H J 0) := by
  have a := slab_area_eq D hD H J hHm hJm t
  rw [polygonProb_ordered _ (slab_measurable hD hHm hJm t) (a.trans_ne h0) (a.trans_ne hfin),
    polygonProb_ordered _ (slab_measurable hD hHm hJm 0) h0 hfin,a]
  exact mul_le_mul_right (setLIntegral_mono' (measurable_ordered _) (fun x hx=>
    labelledFibre_steiner hd hD hHm hJm hH hJ hm ht x hx)) _

#print axioms labelledFibre_steiner
#print axioms iid_steiner
end
end KiwiLean.S0004.IID
