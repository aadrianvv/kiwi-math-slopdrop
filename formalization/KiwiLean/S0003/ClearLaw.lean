import KiwiLean.S0003.SharedCell

/-! Marginalizing the plane offsets. Translating the anchor does not
change any probability once the window contains the projections. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d n : ℕ} {Y : Finset (Coord d)} {x : Coord d} {T : ℝ}

lemma forbidden_in {f : Form d} (b : ∀ y ∈ cluster Y, |f (x+y)| ≤ T) :
    Icc (f x + small Y f) (f x + large Y f) ⊆ Icc (-T) T := by
  obtain ⟨i,hi,c⟩ := Finset.exists_mem_eq_inf' (show (cluster Y).Nonempty from Finset.insert_nonempty _ _)
    (fun u => f u)
  obtain ⟨j,hj,e⟩ := Finset.exists_mem_eq_sup' (show (cluster Y).Nonempty from Finset.insert_nonempty _ _)
    (fun u => f u)
  unfold small large
  rw [c,e,←map_add,←map_add]
  exact Icc_subset_Icc (abs_le.mp (b i hi)).1 (abs_le.mp (b j hj)).2

lemma clear_meas (Y : Finset (Coord d)) (x : Coord d) (f : Form d) :
    MeasurableSet (clear Y x f) := measurableSet_Icc.compl

lemma clear_probability (p : 0 < T) (f : Form d)
    (b : ∀ y ∈ cluster Y, |f (x+y)| ≤ T) :
    (offsetLaw T).real (clear Y x f) = 1 - (1/(2*T))*breadth Y f := by
  let inst := offset_prob p
  have K : f x + small Y f ≤ f x + large Y f :=
    add_le_add le_rfl ((endpoints Y f).1.trans (endpoints Y f).2)
  rw [clear,probReal_compl_eq_one_sub measurableSet_Icc,measureReal_def,offsetLaw,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (forbidden_in b),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [←measureReal_def,Real.volume_real_Icc_of_le K,breadth]
  ring

lemma joined_offsets (F : Fin n → Form d) (x : Coord d) (Y : Finset (Coord d)) :
    {a | Joined F a Finset.univ x Y} = univ.pi (fun i => clear Y x (F i)) := by
  ext a
  simp [joined_iff]

lemma joined_probability (p : 0 < T) (F : Fin n → Form d)
    (b : ∀ i, ∀ y ∈ cluster Y, |F i (x+y)| ≤ T) :
    (iid (Fin n) (offsetLaw T)).real {a | Joined F a Finset.univ x Y} =
      ∏ i, (1 - 1/(2*T)*breadth Y (F i)) := by
  let inst := offset_prob p
  rw [joined_offsets,measureReal_def,iid,Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => clear_probability p _ (b i)

end Arrangement
end KiwiLean.S0003
