import KiwiLean.R404.FillPaintLimit

/-! # Four distinct spanning components of an ordinary annulus

A protected four-arm root, with no fifth arm on a shorter annulus,
detects the full long-arm event precisely by counting monochromatic
components that meet both boundary layers. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
open Fan

def spans (r t : ℕ) (u : Config) : Prop :=
  ∃ (col : Fin 4 → Bool) (P : ∀ i, Passage u r t (col i)),
    ∀ i j, i ≠ j → ¬ Walk (shellSites r t u (col i)) (P i).tip (P j).tip

theorem spans_congr (eq : EqOn u v (GPSLocal.band 0 r t)) :
    spans r t u ↔ spans r t v := by
  have move {u v : Config} (h : EqOn u v (GPSLocal.band 0 r t)) (yes : spans r t u) :
      spans r t v := by
    have e (a) : shellSites r t u a = shellSites r t v a := by
      ext z
      exact ⟨fun hz => ⟨⟨hz.1.1,hz.1.2.1,(h ⟨hz.1.1,hz.2⟩).symm.trans hz.1.2.2⟩,hz.2⟩,
        fun hz => ⟨⟨hz.1.1,hz.1.2.1,(h ⟨hz.1.1,hz.2⟩).trans hz.1.2.2⟩,hz.2⟩⟩
    obtain ⟨col,P,sep⟩ := yes
    refine ⟨col,fun i => ⟨(P i).entry,(P i).tip,(P i).near,(P i).far,?_⟩,?_⟩
    · rw [← e];exact (P i).trace
    intro i j ne
    rw [← e]
    exact sep i j ne
  exact ⟨move eq,move eq.symm⟩

theorem arm_spans (wide : r+1 < t) (yes : physicalArms 0 t u) : spans r t u := by
  obtain ⟨A,loc⟩ := (at_origin ..).mp yes
  obtain ⟨F⟩ := make_fan wide A loc
  refine ⟨c A,F.port,?_⟩
  intro i j ne path
  exact disjoint_left.mp (F.disjoint_clusters ne) ((F.port i).trace.trans path)
    (F.port j).trace

theorem patch_out (wide : r+1 < s) (st : s < t)
    (arms : physicalArms 0 s u) (ok : safe u r s)
    (hx : latticeDist 0 x = t) (hy : latticeDist 0 y = t)
    (path : Walk (patchSites t u a) x y) :
    Walk (shellSites r t u a) x y := by
  let v : Config := fun z => if z = 0 then !a else u z
  have eq (z : Site) (ne : z ≠ 0) : v z = u z := by simp [v,ne]
  have yes : physicalArms 0 s v := (physical_congr (fun {_} hz => eq _ hz.2)).mpr arms
  have read : EqOn v u (GPSLocal.band 0 r s) := by
    intro z hz
    exact eq _ (fun h => hz.2 (by simp [h,boxAround,latticeDist_self]))
  have no : u ∉ failure r s := fun h => h.elim ok.1 ok.2
  have off : v ∉ failure r s := fun h => no ((failure_reads r s read).mp h)
  have cond : safe (shiftConfig 0 v) r s := by
    rw [show shiftConfig 0 v = v by funext z;simp [shiftConfig]]
    exact ⟨fun h => off (.inl h),fun h => off (.inr h)⟩
  have H := solid_move wide yes cond
  have fit (z : Site) (hz : z ∈ boxAround 0 s) :
      z ∈ patchSites t u a ↔ v z = a := by
    have inside : z ∈ boxAround 0 t := Nat.le_trans hz st.le
    by_cases ne : z = 0
    · subst z;simp [patchSites,v]
    simp [patchSites,inside,ne,eq z ne]
  have last (z : Site) (hz : z ∈ boxAround 0 s) :
      z ∈ shellSites r t u a ↔ solid 0 r v z = a := by
    by_cases close : z ∈ boxAround 0 r
    · simp [shellSites,solid,close,v]
    simp [shellSites,solid,close,fit z hz]
  exact (H.walk (fun _ hz => by simp [shellSites,hz]) fit last
    (st.le.trans_eq hx.symm) (st.le.trans_eq hy.symm)).mp path

#print axioms patch_out
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
