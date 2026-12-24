import KiwiLean.R404.Dec23BulkRussoLower
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularGridOrient
import KiwiLean.R404.PartialHarris

/-! A centred four-arm event with a square core and four rectangular
gates. Each arm can use the entire punctured core and its own gate.
White arms point left and right, black arms point up and down. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398 KiwiLean.R398.Arm

def track (r : ℕ) (d : ℤ) : Set Site :=
  {z | -(r:ℤ) ≤ z.1 ∧ z.1 ≤ d ∧ -(r:ℤ) ≤ z.2 ∧ z.2 ≤ r}

def spoke (r d : ℕ) : Set Config :=
  {ω | ∃ u v : Site, adjacent 0 u ∧ v.1 = d ∧
    Walk ((openSites ω ∩ track r d) \ {0}) u v}

def pair (r d : ℕ) : Set Config :=
  spoke r d ∩ orientConfig false true ⁻¹' spoke r d

def exchange (ω : Config) : Config := flipColors (orientConfig true false ω)

def cross (r a b : ℕ) : Set Config := pair r a ∩ exchange ⁻¹' pair r b

theorem spoke_mono {r d : ℕ} {ω ν : Config} (h : ω ∈ spoke r d)
    (inc : ∀ z ∈ track r d, ω z = true → ν z = true) : ν ∈ spoke r d := by
  obtain ⟨u,v,e,endpt,path⟩ := h
  refine ⟨u,v,e,endpt,path.mono ?_⟩
  exact fun z hz => ⟨⟨inc z hz.1.2 hz.1.1,hz.1.2⟩,hz.2⟩

theorem pair_mono {r d : ℕ} {ω ν : Config} (h : ω ∈ pair r d)
    (inc : ∀ z : Site, z.1.natAbs ≤ r+d → z.2.natAbs ≤ r → ω z = true → ν z = true) :
    ν ∈ pair r d := by
  refine ⟨spoke_mono h.1 ?_,spoke_mono (ω:=orientConfig false true ω) (ν:=orientConfig false true ν) h.2 ?_⟩
  · rintro z ⟨a,b,c,e⟩
    exact inc z (by omega) (by omega)
  · rintro z ⟨a,b,c,e⟩
    exact inc (-z) (by change (-z.1).natAbs ≤ _; omega) (by change (-z.2).natAbs ≤ _; omega)

theorem cross_reads (r a b : ℕ) : ReadsColors (boxAround 0 (r+a+b)) (cross r a b) := by
  have move {ω ν : Config} (h : ω ∈ cross r a b) (same : EqOn ω ν (boxAround 0 (r+a+b))) :
      ν ∈ cross r a b := by
    refine ⟨pair_mono h.1 ?_,pair_mono (ω:=exchange ω) (ν:=exchange ν) h.2 ?_⟩
    · intro z hz hy
      have eq := same (show z ∈ boxAround 0 (r+a+b) by
        simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius]; omega)
      exact fun yes => eq.symm.trans yes
    · intro z hz hy
      have eq := same (show (z.2,z.1) ∈ boxAround 0 (r+a+b) by
        simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius]; omega)
      exact fun yes => (congrArg Bool.not eq).symm.trans yes
  exact fun {_ _} h => ⟨fun a => move a h,fun a => move a h.symm⟩

theorem cross_exchange (p : Icc (0:ℝ) 1) (r a b : ℕ) :
    (siteLaw p).real (cross r a b) = (siteLaw (unitInterval.symm p)).real (cross r b a) := by
  have law : MeasurePreserving exchange (siteLaw p) (siteLaw (unitInterval.symm p)) :=
    (Pivotal.measurePreserving_flipColors p).comp (measurePreserving_orientConfig true false p)
  rw [← law.measureReal_preimage ((cross_reads r b a).measurableSet
    (finite_boxAround 0 _)).nullMeasurableSet]
  have rev (ω : Config) : exchange (exchange ω) = ω := by
    funext z
    exact Bool.not_not _
  congr 1
  ext ω
  change (ω ∈ pair r a ∧ exchange ω ∈ pair r b) ↔
    (exchange ω ∈ pair r b ∧ exchange (exchange ω) ∈ pair r a)
  rw [rev,and_comm]

private theorem clip_spoke {r d : ℕ} {ω : Config} {h : ℤ} (pos : 1 ≤ h) (le : h ≤ d)
    (arm : ω ∈ spoke r d) :
    ∃ u v : Site, adjacent 0 u ∧ v.1 = h ∧ Walk ((openSites ω ∩ track r h) \ {0}) u v := by
  obtain ⟨u,v,adj,ve,start,path⟩ := arm
  have extend {z : Site} (hz : z ∈ (openSites ω ∩ track r d) \ {0}) (low : z.1 ≤ h) :
      z ∈ (openSites ω ∩ track r h) \ {0} :=
    ⟨⟨hz.1.1,hz.1.2.1,low,hz.1.2.2.2⟩,hz.2⟩
  have step (z : Site) (w : Walk ((openSites ω ∩ track r d) \ {0}) u z) :
      (∃ t : Site, t.1 = h ∧ Walk ((openSites ω ∩ track r h) \ {0}) u t) ∨
      (z.1 < h ∧ Walk ((openSites ω ∩ track r h) \ {0}) u z) := by
    obtain ⟨beg,p⟩ := w
    induction p with
    | refl =>
      have bound : u.1 ≤ 1 := by simpa using adjacent_first_le adj
      rcases lt_or_eq_of_le (bound.trans pos) with sm|eq
      · exact Or.inr ⟨sm,.refl (extend beg sm.le)⟩
      · exact Or.inl ⟨u,eq,.refl (extend beg eq.le)⟩
    | @tail x y _ e ih =>
      rcases ih with ok | ⟨sm,prev⟩
      · exact Or.inl ok
      have edge := adjacent_first_le e.1
      have next := prev.tail e.1 (extend e.2 (by omega))
      by_cases endpt : y.1 = h
      · exact Or.inl ⟨y,endpt,next⟩
      · exact Or.inr ⟨by omega,next⟩
  obtain ⟨t,endpt,w⟩ := (step v ⟨start,path⟩).resolve_right (fun k => by omega)
  exact ⟨u,t,adj,endpt,w⟩

private theorem to_side {r d n : ℕ} (x : Site) (swap turn : Bool) (c : Bool)
    {ω ν : Config} {h : ℤ} (pos : 1 ≤ h) (le : h ≤ d) (arm : ν ∈ spoke r d)
    (room : ∀ z ∈ track r h, x + orientSite swap turn z ∈ axisRectangle 0 0 n n)
    (color : ∀ z, ν z = true → ω (x + orientSite swap turn z) = c) :
    ∃ z : Site, z.1 = h ∧ sideArm n x (x + orientSite swap turn z) ω c := by
  obtain ⟨u,v,adj,ve,w⟩ := clip_spoke pos le arm
  have e := adjacent_orientSite adj swap turn
  rw [orientSite_zero] at e
  have fresh : adjacent x (x + orientSite swap turn u) := by
    simpa using (adjacent_add_left_iff x _ _).mpr e
  refine ⟨v,ve,x + orientSite swap turn u,fresh,?_⟩
  let V := {z : Site | z ∈ axisRectangle 0 0 n n ∧ z ≠ x ∧ ω z = c}
  let U := (fun z : Site => x+z) ⁻¹' V
  have walk : Walk U (orientSite swap turn u) (orientSite swap turn v) := by
    apply w.orient_of_mapsTo
    intro z hz
    refine ⟨room _ hz.1.2,?_,color _ hz.1.1⟩
    intro eq
    have zero : orientSite swap turn z = 0 := add_left_cancel (eq.trans (add_zero x).symm)
    exact hz.2 ((orientSite_involutive swap turn).injective (zero.trans (orientSite_zero _ _).symm))
  exact walk.add_left x (fun _ hz => hz)

theorem cross_lands_at {r s a : ℕ} (rp : 0 < r) (rs : r ≤ s) (reach : 3*s ≤ a)
    {x : Site} (xlo : (s:ℤ) ≤ x.1) (xhi : x.1 ≤ 2*(s:ℤ))
    (ylo : (s:ℤ) ≤ x.2) (yhi : x.2 ≤ 2*(s:ℤ)) :
    shiftConfig x ⁻¹' cross r a a ⊆ landedSides (4*s) x := by
  intro ω h
  have site : x ∈ axisRectangle 0 0 (4*s) (4*s) := by
    simp only [axisRectangle,mem_prod,mem_Icc]; omega
  have L : orientConfig false true (shiftConfig x ω) ∈ spoke r a := h.1.2
  have R : shiftConfig x ω ∈ spoke r a := h.1.1
  have B : orientConfig false true (exchange (shiftConfig x ω)) ∈ spoke r a := h.2.2
  have T : exchange (shiftConfig x ω) ∈ spoke r a := h.2.1
  obtain ⟨l,hl,left⟩ := to_side (n:=4*s) (ω:=ω) x false true true (h:=x.1)
    (by omega) (by omega) L (by
      rintro z ⟨a,b,c,d⟩; simp only [axisRectangle,mem_prod,mem_Icc]; simp [orientSite]; omega) (fun _ ht => ht)
  obtain ⟨y,hr,right⟩ := to_side (n:=4*s) (ω:=ω) x false false true (h:=4*(s:ℤ)-x.1)
    (by omega) (by omega) R (by
      rintro z ⟨a,b,c,d⟩; simp only [axisRectangle,mem_prod,mem_Icc]; simp [orientSite]; omega) (fun _ ht => ht)
  obtain ⟨b,hb,down⟩ := to_side (n:=4*s) (ω:=ω) x true true false (h:=x.2)
    (by omega) (by omega) B (by
      rintro z ⟨a,b,c,d⟩; simp only [axisRectangle,mem_prod,mem_Icc]; simp [orientSite]; omega)
    (fun _ ht => by simpa [orientConfig,exchange,flipColors,orientSite,shiftConfig] using ht)
  obtain ⟨t,ht,up⟩ := to_side (n:=4*s) (ω:=ω) x true false false (h:=4*(s:ℤ)-x.2)
    (by omega) (by omega) T (by
      rintro z ⟨a,b,c,d⟩; simp only [axisRectangle,mem_prod,mem_Icc]; simp [orientSite]; omega)
    (fun _ ht => by simpa [orientConfig,exchange,flipColors,orientSite,shiftConfig] using ht)
  exact ⟨site,_,_,_,_,by simp [orientSite,hl],by simp [orientSite,hr],
    by simp [orientSite,hb],by simp [orientSite,ht],left,right,down,up⟩

theorem cross_lands {r s : ℕ} (rp : 0 < r) (rs : r ≤ s) (reach : 3*s ≤ 34*r)
    {x : Site} (central : x ∈ centralBoard s) :
    shiftConfig x ⁻¹' cross r (34*r) (34*r) ⊆ landedSides (4*s) x := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp central
  obtain ⟨xlo,xhi⟩ := Finset.mem_Icc.mp hx
  obtain ⟨ylo,yhi⟩ := Finset.mem_Icc.mp hy
  exact cross_lands_at rp rs reach xlo (by omega) ylo (by omega)

#print axioms cross_exchange
#print axioms cross_lands
end KiwiLean.R404.Triangular.Nolin.Gates
