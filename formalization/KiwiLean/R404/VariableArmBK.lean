import KiwiLean.R404.VariableHarris
import KiwiLean.R404.Dec23CrowdedComponentPrice
import KiwiLean.R404.Dec23AnnularBothGates
import KiwiLean.R404.TriangularPivotalColorSwap

/-! The two open and two closed continuations of a pivotal box
can be priced separately under a site-dependent bias. Domination
reduces each pair to an ordinary homogeneous BK estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSMarks
open Set MeasureTheory Pivotal RecordCross ArmMenger
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {p : Bias} {f : Site → Bias} {z : Site} {s t : ℕ}

theorem dominated_up {A : Set Config} (meas : MeasurableSet A) (inc : IncreasingColors A)
    (bound : ∀ x, f x ≤ p) : (variableLaw f).real A ≤ (siteLaw p).real A := by
  rw [← (measurePreserving_varied f).measureReal_preimage meas.nullMeasurableSet,
    ← (measurePreserving_configuration p).measureReal_preimage meas.nullMeasurableSet]
  refine measureReal_mono ?_
  intro m hm
  exact inc hm (fun x hx => monotone_configuration m (bound x) x hx)

theorem dominated_down {A : Set Config} (meas : MeasurableSet A) (dec : DownwardColors A)
    (bound : ∀ x, p ≤ f x) : (variableLaw f).real A ≤ (siteLaw p).real A := by
  rw [← (measurePreserving_varied f).measureReal_preimage meas.nullMeasurableSet,
    ← (measurePreserving_configuration p).measureReal_preimage meas.nullMeasurableSet]
  refine measureReal_mono ?_
  intro m hm
  exact dec hm (fun x hx => monotone_configuration m (bound x) x hx)

private theorem twin_inc : IncreasingColors (twinOpenAnnulus z s t) := by
  rintro ω ν ⟨U,V,dis,u,v⟩ up
  have move {W : Set Site} (w : annWitness ν z s t W) : annWitness ω z s t W :=
    ⟨fun x hx => ⟨up x (w.1 hx).1,(w.1 hx).2⟩,w.2⟩
  exact ⟨U,V,dis,move u,move v⟩

private theorem twin_dec : DownwardColors (flipColors ⁻¹' twinOpenAnnulus z s t) := by
  intro ω ν h up
  refine twin_inc (old:=flipColors ν) (new:=flipColors ω) h ?_
  intro x hx
  change (!ω x) = true at hx
  change (!ν x) = true
  simp only [Bool.not_eq_true'] at hx ⊢
  cases e : ν x
  · rfl
  exact (Bool.false_ne_true (hx.symm.trans (up x e))).elim

theorem variable_pairs (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) (s t : ℕ) :
    (variableLaw f).real (twinOpenAnnulus z s t ∩ (flipColors ⁻¹' twinOpenAnnulus z s t)) ≤
      ((siteLaw p).real {ω | OpenAnnulus ω z s t})^4 := by
  let E := twinOpenAnnulus z s t
  have fin : (annMask z s t).Finite := (finite_boxAround ..).subset inter_subset_left
  have rd := twin_annulus_reads z s t
  have dark : ReadsSites (annMask z s t) (flipColors ⁻¹' E) :=
    fun ω ν same => rd _ _ fun x hx => congrArg Bool.not (same x hx)
  have one := dominated_up (cylinder_measurable fin rd) twin_inc (fun x => (bound x).2)
  have two := dominated_down (cylinder_measurable fin dark) twin_dec (fun x => (bound x).1)
  have flip : MeasurePreserving flipColors (siteLaw (unitInterval.symm p)) (siteLaw p) := by
    simpa only [dual_dual] using measurePreserving_flipColors (unitInterval.symm p)
  rw [flip.measureReal_preimage (cylinder_measurable fin rd).nullMeasurableSet] at two
  have bk := twin_annulus_bk p z s t
  apply (variable_harris f fin rd dark twin_inc twin_dec).trans
  exact (mul_le_mul (one.trans bk) (two.trans bk) measureReal_nonneg (by positivity)).trans_eq (by ring)

private theorem split_four {ω : Config} (sp : 1 ≤ s) (st : s < t) (hit : FourBox ω z t) :
    FourBox ω z s ∧ ω ∈ twinOpenAnnulus z (s+1) t ∩
      (flipColors ⁻¹' twinOpenAnnulus z (s+1) t) := by
  obtain ⟨A⟩ := hit
  let U i := A.region i ∩ (boxAround z (s+1-1))ᶜ
  have witness (i : Fin 2 ⊕ Fin 2) {ν : Config} (col : A.region i ⊆ openSites ν) :
      annWitness ν z (s+1) t (U i) := by
    have low : A.source i ∈ boxAround z (s+1-1) := (show latticeDist z (A.source i) ≤ 1 from A.starts i).trans (by omega)
    have high : A.target i ∉ boxAround z (s+1-1) := by
      change ¬latticeDist z _ ≤ _
      rw [A.ends]; omega
    obtain ⟨a,ha,road⟩ := after_last_inner (by omega : 1 ≤ s+1) (A.walk i) low high
    exact ⟨fun _ h => ⟨col h.1,(A.colored _ h.1).2,h.2⟩,a,_,ha,A.ends _,road⟩
  have light (i : Fin 2) : annWitness ω z (s+1) t (U (.inl i)) :=
    witness _ (fun _ hx => (A.colored (.inl i) hx).1)
  have dark (i : Fin 2) : annWitness (flipColors ω) z (s+1) t (U (.inr i)) := by
    apply witness
    intro x hx
    have col : ω x = false := (A.colored (.inr i) hx).1
    change (!ω x) = true
    simp [col]
  have sep {i j : Fin 2 ⊕ Fin 2} (diff : i ≠ j) : Disjoint (U i) (U j) :=
    (A.disjoint diff).mono inter_subset_left inter_subset_left
  exact ⟨⟨clip_outer_bundle A sp st⟩,
    ⟨_,_,sep (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inl 1),light 0,light 1⟩,
    ⟨_,_,sep (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1),dark 0,dark 1⟩⟩

theorem variable_four_outer (bound : ∀ x, unitInterval.symm p ≤ f x ∧ f x ≤ p)
    (z : Site) {s t : ℕ} (sp : 1 ≤ s) (st : s < t) :
    (variableLaw f).real {ω | FourBox ω z t} ≤ (variableLaw f).real {ω | FourBox ω z s} *
      ((siteLaw p).real {ω | OpenAnnulus ω z (s+1) t})^4 := by
  let E := twinOpenAnnulus z (s+1) t
  have rd := twin_annulus_reads z (s+1) t
  have pairs : ReadsSites (annMask z (s+1) t) (E ∩ (flipColors ⁻¹' E)) :=
    fun ω ν eq => and_congr (rd _ _ eq) (rd _ _ fun x hx => congrArg Bool.not (eq x hx))
  have fin : (annMask z (s+1) t).Finite := (finite_boxAround ..).subset inter_subset_left
  have off : Disjoint (boxAround z s) (annMask z (s+1) t) :=
    disjoint_left.mpr fun _ a b => b.2 (by simpa only [Nat.add_sub_cancel] using a)
  have sub : {ω | FourBox ω z t} ⊆ {ω | FourBox ω z s} ∩ (E ∩ (flipColors ⁻¹' E)) :=
    fun _ hit => split_four sp st hit
  apply (measureReal_mono sub).trans
  rw [variable_inter f (finite_boxAround ..) fin off (reads_fourBox _ _) pairs]
  exact mul_le_mul_of_nonneg_left (variable_pairs bound ..) measureReal_nonneg

#print axioms variable_four_outer
end KiwiLean.R404.Triangular.GPSMarks
