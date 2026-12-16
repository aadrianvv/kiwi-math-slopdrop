import KiwiLean.R404.TriangularReservoirShell
import KiwiLean.R404.ReservoirCoupling

/-! R404: FISHER §3's bounded-scale frequency argument on the
actual triangular Bernoulli lattice. From a finite nonempty enclosed
region, a horizontal ray reaches the boundary even when any one
specified interior site is closed. This gives consecutive integers
with uniform atom probabilities and hence the phase gap up to π. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem Walk.symm {U : Set Site} {x y : Site} (h : Walk U x y) : Walk U y x := by
  obtain ⟨hx,hw⟩ := h
  induction hw with
  | refl => exact Walk.refl hx
  | tail hprev he ih =>
    exact ((Walk.refl he.2).tail (adjacent_symm he.1) (Walk.target_mem ⟨hx,hprev⟩)).trans ih

def horizontalRay (x : Site) (d : ℤ) (n : ℕ) : Site :=
  (x.1+d*n,x.2)

theorem horizontalRay_zero (x : Site) (d : ℤ) : horizontalRay x d 0 = x := by
  simp [horizontalRay]

theorem adjacent_horizontalRay (x : Site) {d : ℤ} (hd : d = 1 ∨ d = -1) (n : ℕ) :
    adjacent (horizontalRay x d n) (horizontalRay x d (n+1)) := by
  left
  refine ⟨?_,rfl⟩
  have he : (horizontalRay x d (n+1)).1 - (horizontalRay x d n).1 = d := by
    simp only [horizontalRay, Nat.cast_add, Nat.cast_one]
    ring
  rw [he]
  rcases hd with rfl | rfl <;> norm_num

theorem horizontalRay_injective (x : Site) {d : ℤ} (hd : d = 1 ∨ d = -1) :
    Injective (horizontalRay x d) := by
  intro n m h
  have hh := congrArg Prod.fst h
  rcases hd with rfl | rfl <;> simp only [horizontalRay,one_mul,neg_mul] at hh <;> omega

/-- Choose the direction away from the closed vertex in the first
coordinate; equality at the start is harmless if the rows differ. -/
theorem exists_horizontalRay_avoiding {x c : Site} (hxc : x ≠ c) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ n : ℕ, horizontalRay x d n ≠ c := by
  by_cases hh : c.1 ≤ x.1
  · refine ⟨1,Or.inl rfl,?_⟩
    intro n h
    cases n with
    | zero => exact hxc ((horizontalRay_zero x 1).symm.trans h)
    | succ n =>
      have he := congrArg Prod.fst h
      simp only [horizontalRay,one_mul,Nat.cast_succ] at he
      omega
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro n h
    have he := congrArg Prod.fst h
    simp only [horizontalRay,neg_mul,one_mul] at he
    omega

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

/-- Follow a straight open ray until its first exit from the finite
reservoir. The exit step hits the wired boundary by lattice separation. -/
theorem mem_wiredCluster_of_open_ray {i : ι} (hfin : (G.interior i).Finite)
    {bits : G.interior i → Bool} {x : Site} (hx : x ∈ G.interior i)
    {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hop : ∀ (n : ℕ) (hn : horizontalRay x d n ∈ G.interior i),
      bits ⟨horizontalRay x d n,hn⟩ = true) :
    x ∈ G.wiredCluster i bits := by
  have he : ∃ n : ℕ, horizontalRay x d n ∉ G.interior i := by
    by_contra! h
    let _ : Finite (G.interior i) := hfin.to_subtype
    let _ : Finite ℕ := Finite.of_injective
      (fun n => (⟨horizontalRay x d n,h n⟩ : G.interior i))
      (fun _ _ hab => horizontalRay_injective x hd (congrArg Subtype.val hab))
    exact _root_.not_finite ℕ
  let k := Nat.find he
  have hk : horizontalRay x d k ∉ G.interior i := Nat.find_spec he
  have hprev (n : ℕ) (hn : n < k) : horizontalRay x d n ∈ G.interior i := by
    by_contra h
    exact (Nat.not_le_of_lt hn) (Nat.find_min' he h)
  have hk0 : k ≠ 0 := by
    intro h
    exact hk (by simpa only [h,horizontalRay_zero] using hx)
  have hwalk (n : ℕ) (hn : n < k) : Walk (G.wiredSites i bits) x (horizontalRay x d n) := by
    induction n with
    | zero =>
      rw [horizontalRay_zero]
      have hh := hop 0 (hprev 0 hn)
      have ee : (⟨horizontalRay x d 0,hprev 0 hn⟩ : G.interior i) = ⟨x,hx⟩ :=
        Subtype.ext (horizontalRay_zero x d)
      rw [ee] at hh
      exact Walk.refl (Or.inr ⟨hx,hh⟩)
    | succ n ih =>
      exact (ih (by omega)).tail (adjacent_horizontalRay x hd n)
        (Or.inr ⟨hprev _ hn,hop _ (hprev _ hn)⟩)
  have hh : k-1+1 = k := by omega
  have hj : k-1 < k := by omega
  have hstep := adjacent_horizontalRay x hd (k-1)
  rw [hh] at hstep
  have hb := G.separates i (hprev _ hj) hstep hk
  exact ⟨hx,horizontalRay x d k,hb,((hwalk _ hj).tail hstep (Or.inl hb)).symm⟩

theorem wiredCluster_allOpen {i : ι} (hfin : (G.interior i).Finite) :
    G.wiredCluster i (fun _ => true) = G.interior i := by
  ext x
  exact ⟨fun h => h.1,fun hx => G.mem_wiredCluster_of_open_ray hfin hx (Or.inl rfl) (fun _ _ => rfl)⟩

def oneClosed (i : ι) (c : Site) (x : G.interior i) : Bool :=
  if x.val = c then false else true

theorem wiredCluster_oneClosed {i : ι} (hfin : (G.interior i).Finite) (c : Site) :
    G.wiredCluster i (G.oneClosed i c) = G.interior i \ {c} := by
  ext x
  constructor
  · rintro ⟨hx,z,hz,hw⟩
    refine ⟨hx,?_⟩
    intro hc
    rcases hw.target_mem with hb | ⟨_,hop⟩
    · exact Set.disjoint_left.mp (G.boundary_visible i i) hb hx
    · have hxc : x = c := hc
      simp [oneClosed,hxc] at hop
  · intro hx
    obtain ⟨d,hd,ha⟩ := exists_horizontalRay_avoiding (show x ≠ c from hx.2)
    exact G.mem_wiredCluster_of_open_ray hfin hx.1 hd (fun n _ => by simp [oneClosed,ha n])

/-- Product over one actual strict interior. -/
def interiorLaw (i : ι) (p : Set.Icc (0 : ℝ) 1) : Measure (G.interior i → Bool) :=
  Measure.infinitePi (fun _ : G.interior i => bernoulliMeasure true false p)

instance (i : ι) (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (G.interiorLaw i p) := by
  unfold interiorLaw
  infer_instance

def wiredMassLaw (i : ι) (p : Set.Icc (0 : ℝ) 1) : Measure ℕ :=
  (G.interiorLaw i p).map (G.wiredMass i)

theorem wire_config_atom_lower {i : ι} (hfin : (G.interior i).Finite)
    (p : Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (hp : ε ≤ (p : ℝ))
    (hq : ε ≤ 1 - (p : ℝ)) (bits : G.interior i → Bool) :
    ε ^ (G.interior i).ncard ≤ (G.interiorLaw i p).real {bits} := by
  let _ : Fintype (G.interior i) := hfin.fintype
  let μ := bernoulliMeasure true false p
  have hcolor (a : Bool) : ENNReal.ofReal ε ≤ μ {a} := by
    have ht : μ {a} ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_le_iff_le_toReal ht, ← measureReal_def]
    cases a with
    | false =>
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem _
        (measurableSet_singleton _) (by simp) (by simp)]
      exact hq
    | true =>
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton _) (by simp) (by simp)]
      exact hp
  have hprod : (ENNReal.ofReal ε) ^ (G.interior i).ncard ≤ G.interiorLaw i p {bits} := by
    rw [interiorLaw, Measure.infinitePi_eq_pi, Measure.pi_singleton]
    calc
      _ = ∏ _x : G.interior i, ENNReal.ofReal ε := by
        rw [Finset.prod_const, Finset.card_univ, Set.fintypeCard_eq_ncard]
      _ ≤ _ := Finset.prod_le_prod (fun x _ => hcolor (bits x))
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hε, measureReal_def] using
    (ENNReal.toReal_mono (measure_ne_top _ _) hprod)

theorem wiredMassLaw_probability {i : ι} (hfin : (G.interior i).Finite)
    (p : Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (G.wiredMassLaw i p) :=
  (Measure.isProbabilityMeasure_map_iff (G.measurable_wiredMass hfin).aemeasurable).mpr inferInstance

theorem wiredMassLaw_atom_lower {i : ι} (hfin : (G.interior i).Finite)
    (p : Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (hp : ε ≤ (p : ℝ))
    (hq : ε ≤ 1 - (p : ℝ)) (bits : G.interior i → Bool) :
    ε ^ (G.interior i).ncard ≤ (G.wiredMassLaw i p).real {G.wiredMass i bits} := by
  rw [wiredMassLaw, map_measureReal_apply (G.measurable_wiredMass hfin) (measurableSet_singleton _)]
  exact (G.wire_config_atom_lower hfin p hε hp hq bits).trans
    (measureReal_mono (by intro a ha; rw [mem_singleton_iff.mp ha]; rfl))

/-- Uniform in the finite enclosure's shape and location. The high
frequency proof does not assume any absence of lattice periodicity. -/
theorem wiredMassLaw_phaseCoupling {i : ι} (hfin : (G.interior i).Finite)
    {c : Site} (hc : c ∈ G.interior i) {N : ℕ} (hN : (G.interior i).ncard ≤ N)
    (p : Set.Icc (0 : ℝ) 1) {ε θ b : ℝ} (hε : 0 ≤ ε) (hp : ε ≤ (p : ℝ))
    (hq : ε ≤ 1 - (p : ℝ)) (hθ : b ≤ |θ|) (hπ : |θ| ≤ Real.pi) :
    PhaseCouplingCertificate (G.wiredMassLaw i p) θ b 1 ((ε ^ N) ^ 2) := by
  let _ : IsProbabilityMeasure (G.wiredMassLaw i p) := G.wiredMassLaw_probability hfin p
  have hsmall : ε ^ N ≤ ε ^ (G.interior i).ncard :=
    pow_le_pow_of_le_one hε (hp.trans p.property.2) hN
  have hlarge : 0 < (G.interior i).ncard :=
    (Set.ncard_pos hfin).mpr ⟨c,hc⟩
  have hbig : (G.interior i).ncard - 1 + 1 = (G.interior i).ncard := by omega
  apply phaseCouplingCertificate_of_consecutive ((G.interior i).ncard-1) le_rfl
    (pow_nonneg hε _) hθ hπ
  · have hh := (hsmall.trans (G.wiredMassLaw_atom_lower hfin p hε hp hq (G.oneClosed i c)))
    rwa [wiredMass, G.wiredCluster_oneClosed hfin c, Set.ncard_sdiff_singleton_of_mem hc] at hh
  · have hh := (hsmall.trans (G.wiredMassLaw_atom_lower hfin p hε hp hq (fun _ => true)))
    rwa [wiredMass, G.wiredCluster_allOpen hfin, ← hbig] at hh

#print axioms wiredCluster_oneClosed
#print axioms wire_config_atom_lower
#print axioms wiredMassLaw_phaseCoupling

end ReservoirGeometry
end KiwiLean.R404.Triangular
