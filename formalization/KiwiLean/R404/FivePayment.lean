import KiwiLean.R404.FiveWall
import KiwiLean.R404.FiveLanding
import KiwiLean.R404.FiveMaintain
import KiwiLean.R404.FiveTwin
import KiwiLean.R404.GatePositive

/-! A union over landing patches has bounded size. For each
admissible patch, partial Harris pays the corresponding attachment. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates
open scoped Classical

variable {n R Q m l h D N : ℕ} {u : Fin 5 → Site} {z : Site} {ω : Config}

theorem nucleus_reads : ReadsColors (boxAround z (70*h)) (nucleus z h) := by
  have move {ω ν : Config} (e : EqOn ω ν (boxAround z (70*h)))
      (yes : ω ∈ nucleus z h) : ν ∈ nucleus z h := by
    obtain ⟨x,hx,col,hit⟩ := yes
    have d : latticeDist z x ≤ h := hx
    refine ⟨x,hx,(e (show latticeDist z x ≤ 70*h by omega)).symm.trans col,
      (centre_reads x h ?_).mp hit⟩
    intro q hq
    have : latticeDist x q ≤ 69*h := hq
    exact e ((latticeDist_triangle z x q).trans (by omega))
  exact fun {_ _} he => ⟨move he,move he.symm⟩

theorem landing_reads : ReadsColors (axisRectangle 0 0 n n ∩ {x | R ≤ latticeDist z x})
    (landing n z R m h u) := by
  have move {ω ν : Config} (he : EqOn ω ν (axisRectangle 0 0 n n ∩ {x | R ≤ latticeDist z x}))
      (yes : ω ∈ landing n z R m h u) : ν ∈ landing n z R m h u := by
    obtain ⟨A,π,perm,near⟩ := yes
    refine ⟨{ A with colour := ?_ },π,perm,near⟩
    intro i x hx
    refine (he (show x ∈ _ ∩ {x | R ≤ latticeDist z x} from ⟨A.board i hx,?_⟩)).symm.trans
      (A.colour i x hx)
    rcases A.outer i hx with eq|out
    · exact (eq.symm ▸ A.edge i).ge
    exact (lt_of_not_ge (show ¬latticeDist z x ≤ R from out)).le
  exact fun {_ _} he => ⟨move he,move he.symm⟩

theorem nucleus_lower {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop, ∀ z, c ≤ (siteLaw critical).real (nucleus z h) := by
  obtain ⟨c,cp,law⟩ := critical_pivotal_lower dp sharp
  refine ⟨c,cp,?_⟩
  filter_upwards [law] with h price z
  change c ≤ (siteLaw critical).real (nucleus 0 h) at price
  have shift : (siteLaw critical).real (shiftConfig z ⁻¹' nucleus 0 h) =
      (siteLaw critical).real (nucleus 0 h) :=
    (measurePreserving_shiftConfig critical z).measureReal_preimage
      (nucleus_reads.measurableSet (finite_boxAround ..)).nullMeasurableSet
  rw [←shift] at price
  refine price.trans (measureReal_mono ?_)
  rintro ω ⟨x,hx,op,core⟩
  refine ⟨z+x,?_,op,?_⟩
  · have eq := latticeDist_add_left z 0 x
    rw [add_zero] at eq
    exact eq.trans_le hx
  have eq : shiftConfig (z+x) ω = shiftConfig x (shiftConfig z ω) := by
    funext y
    simp only [shiftConfig,add_assoc]
  exact (show shiftConfig (z+x) ω ∈ cross h (34*h) (34*h) by rw [eq]; exact core)

private theorem grid_cost (D h R : ℕ) {c : ℝ} (cp : 0 < c) {A B : Set Config}
    (E : (Fin 5 → ↥(cutGrid R h D)) → Set Config)
    (cover : A ⊆ ⋃ j, E j)
    (each : ∀ j, (E j).Nonempty → (siteLaw critical).real (E j) * c ≤ (siteLaw critical).real B) :
    (siteLaw critical).real A ≤ (((644*D:ℕ):ℝ)^5 / c) * (siteLaw critical).real B := by
  let I := Fin 5 → ↥(cutGrid R h D)
  have card : Fintype.card I ≤ (644*D)^5 := by
    simp only [I,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left (cutGrid_card ..) _
  have bound (j : I) : (siteLaw critical).real (E j) ≤ (siteLaw critical).real B / c := by
    rcases (E j).eq_empty_or_nonempty with none|yes
    · rw [none,measureReal_empty]; positivity
    exact (le_div_iff₀ cp).mpr (each j yes)
  apply ((measureReal_mono cover).trans (measureReal_iUnion_fintype_le E)).trans
  apply (Finset.sum_le_sum (fun j _ => bound j)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_mul_eq_mul_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast card) measureReal_nonneg) cp.le

theorem inward_price (D N : ℕ) (dp : 1 ≤ D) {d : ℝ} (pos : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ {n R m : ℕ} {z : Site},
      0 < n → boxAround z (2*(4*R)) ⊆ axisRectangle 0 0 n n →
      45*h ≤ R → m ≤ R → 1200*h < m → 4*R ≤ N*(h/64) → 2*(4*R) ≤ 160*D*h →
      (siteLaw critical).real (exterior5 n z (4*R) m) ≤
        C * (siteLaw critical).real (twin n z (2*(4*R))) := by
  obtain ⟨a,ap,law⟩ := nucleus_lower pos sharp
  obtain ⟨b,bp,pay⟩ := Trials.pay (N+1)
  refine ⟨(((644*D:ℕ):ℝ)^5 / (a*b)),by positivity,?_⟩
  filter_upwards [law,eventually_ge_atTop 3] with h low hp n R m z np board large mr sep far size
  let I := Fin 5 → ↥(cutGrid (4*R) h D)
  let point := fun (j : I) i => z + (j i).val
  let E := fun j : I => {ω | ω ∈ landing n z (4*R) m h (point j) ∧
    Nonempty (Branch z (4*R) m h (N+1) (point j))}
  have small : boxAround z (4*R) ⊆ axisRectangle 0 0 n n :=
    fun _ hx => board ((show latticeDist z _ ≤ 4*R from hx).trans (by omega))
  apply grid_cost D h (4*R) (mul_pos ap bp) E
  · exact fun _ yes => mem_iUnion.mpr (landing_cover np small (by omega) large mr sep far dp size yes)
  rintro j ⟨_,_,⟨P⟩⟩
  let S := axisRectangle 0 0 n n ∩ {x | 4*R ≤ latticeDist z x}
  have fin : S.Finite := (axisRectangle_finite ..).subset inter_subset_left
  let L := landing n z (4*R) m h (point j)
  have off : Disjoint S (boxAround z (70*h)) := disjoint_left.mpr fun _ a b => by
    have := a.2.trans (show latticeDist z _ ≤ 70*h from b)
    omega
  have read : ReadsColors S L := landing_reads
  have prod : (siteLaw critical).real (L ∩ nucleus z h) =
      (siteLaw critical).real L * (siteLaw critical).real (nucleus z h) :=
    measureReal_inter_of_reads critical fin (finite_boxAround ..) off
      (fun _ _ e => read (fun {_} hx => e _ hx)) (fun _ _ e => nucleus_reads (fun {_} hx => e _ hx))
  have rd : ReadsColors (S ∪ boxAround z (70*h)) (L ∩ nucleus z h) :=
    fun {_ _} e => and_congr (read (e.mono subset_union_left)) (nucleus_reads (e.mono subset_union_right))
  have sub : E j ⊆ L := fun _ h => h.1
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (measureReal_mono sub) (low z) ap.le measureReal_nonneg)
    bp.le).trans
  rw [←prod]
  exact pay P.toTrials hp (fin.union (finite_boxAround ..)) rd P.maintain (fun {_} yes ok => P.twin hp (by omega) board yes ok)

theorem outward_price (D N : ℕ) (dp : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R Q m l h : ℕ} {z : Site},
      NearMiddle Q z → 1 ≤ R → 4*R ≤ Q → 4*m ≤ R → 40*h ≤ Q → 3 ≤ h → l ≤ Q →
      1200*h < l → 12*Q ≤ N*(h/64) →
      (siteLaw critical).real (⋃ j : Fin 5 → ↥(cutGrid Q h D),
          fan R Q m l h (fun i => (j i).val)) ≤ C * (siteLaw critical).real (exterior5 (16*Q) z R m) := by
  obtain ⟨b,bp,pay⟩ := Trials.pay (N+1)
  refine ⟨(((644*D:ℕ):ℝ)^5 / b),by positivity,?_⟩
  intro R Q m l h z near rp gap mr small hp lq sep far
  let E := fun j : Fin 5 → ↥(cutGrid Q h D) => fan R Q m l h (fun i => (j i).val)
  apply grid_cost D h Q bp E Subset.rfl
  rintro j ⟨_,⟨A⟩⟩
  obtain ⟨arcs⟩ := outside A.layout (by omega) lq
  obtain ⟨P⟩ := rays_of_outside arcs A.mark (by omega) sep far
  let Z := exterior5 (16*Q) z R m
  have shift : (siteLaw critical).real (shiftConfig (-z) ⁻¹' Z) ≤ (siteLaw critical).real Z := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have law := measurePreserving_shiftConfig critical (-z)
    have step := Measure.le_map_apply (μ:=siteLaw critical) law.measurable.aemeasurable Z
    rwa [law.map_eq] at step
  apply le_trans _ shift
  apply pay P.toTrials hp (finite_boxAround ..) fan_reads (Fan.maintain P)
  rintro ω ⟨F⟩ ok
  exact F.exterior_of_linked P near rp gap mr small hp ok

#print axioms inward_price
#print axioms outward_price
end KiwiLean.R404.Triangular.Five
