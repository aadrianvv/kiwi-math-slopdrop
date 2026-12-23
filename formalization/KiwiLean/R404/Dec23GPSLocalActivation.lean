import KiwiLean.R404.Dec23GPSUnstablePivotCost
import KiwiLean.R404.Dec23GPSLocalPivotArms
import KiwiLean.R404.Dec23GPSQuadRusso

/-! A true four-flank event in an admissible intermediate field is
measurable using only a single finite lattice box. The candidate event
at a fixed site ignores the activation bit of that very site, even when
the initial four-arm geometry and retention mask depend on the complete
critical field. -/
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open Pivotal

def core (i : Site) (t : ℕ) (u : Config) : Prop :=
  (∃ L H : OpenFlank u i t, Disjoint L.region H.region) ∧ TwoClosedArms u i 2 t

def switchedCore (i : Site) (t : ℕ) (w act : Config) : Prop :=
  ∃ v : Config, (∀j,j≠i → v j≠w j → act j=true) ∧ core i t (Function.update v i false)

theorem core_congr {i : Site} {t : ℕ} {u v : Config} (h : EqOn u v (boxAround i t)) : core i t u ↔ core i t v := by
  let move {p q : Config} (e : EqOn p q (boxAround i t)) (A : OpenFlank p i t) : OpenFlank q i t :=
    ⟨A.region,A.source,A.target,fun x mem => ⟨(e (A.good mem).2).symm.trans (A.good mem).1,(A.good mem).2⟩,
      A.near,A.far,A.walk⟩
  have send {p q : Config} (e : EqOn p q (boxAround i t)) : core i t p → core i t q := by
    rintro ⟨⟨A,B,sep⟩,⟨U,V,a,b,x,y,dis,uc,vc,na,nb,fx,fy,wa,wb⟩⟩
    exact ⟨⟨move e A,move e B,sep⟩,U,V,a,b,x,y,dis,
      fun z hz => ⟨(e (uc hz).2).symm.trans (uc hz).1,(uc hz).2⟩,
      fun z hz => ⟨(e (vc hz).2).symm.trans (vc hz).1,(vc hz).2⟩,na,nb,fx,fy,wa,wb⟩
  exact ⟨send h,send h.symm⟩

theorem switched_local {i : Site} {t : ℕ} {w w' a a' : Config}
    (we : EqOn w w' (boxAround i t)) (ae : ∀j∈boxAround i t,j≠i → a j=a' j) :
    switchedCore i t w a ↔ switchedCore i t w' a' := by
  have send {base base' act act' : Config} (be : EqOn base base' (boxAround i t))
      (ab : ∀j∈boxAround i t,j≠i → act j=act' j) : switchedCore i t base act → switchedCore i t base' act' := by
    rintro ⟨u,allowed,c⟩
    let z (j : Site) := if j∈boxAround i t then u j else base' j
    refine ⟨z,fun j ne nd => ?_,(core_congr ?_).mp c⟩
    · by_cases jb : j∈boxAround i t
      · rw [← ab j jb ne];apply allowed j ne
        intro eq
        exact nd (by simp [z,jb,eq,be jb])
      · exact (nd (by simp [z,jb])).elim
    · intro j jb
      by_cases ji : j=i
      · subst j;simp
      · simp only [Function.update_of_ne ji,z,ite_eq_left jb]
  exact ⟨send we ae,send we.symm (fun j h n => (ae j h n).symm)⟩

theorem measurable_switched (i : Site) (t : ℕ) : MeasurableSet {p : Config × Config | switchedCore i t p.1 p.2} := by
  let S := (finite_boxAround i t).toFinset
  let view (p : Config × Config) := (S.restrict p.1,S.restrict p.2)
  let A : Set ((S→Bool) × (S→Bool)) := {a | switchedCore i t (GPSPlane.fill S a.1) (GPSPlane.fill S a.2)}
  have eq : {p : Config × Config | switchedCore i t p.1 p.2}=view ⁻¹' A := by
    ext p
    have H (w : Config) : EqOn w (GPSPlane.fill S (S.restrict w)) (boxAround i t) := by
      intro j jb
      have jS : j∈S := by simpa only [S,Set.Finite.mem_toFinset] using jb
      simp [GPSPlane.fill,jS,Finset.restrict]
    exact switched_local (H p.1) (fun j jb _ => H p.2 jb)
  have mv : Measurable view := ((GPSPlane.restrict_law S 0).measurable.comp measurable_fst).prodMk
    ((GPSPlane.restrict_law S 0).measurable.comp measurable_snd)
  exact eq ▸ mv (Set.to_countable _).measurableSet

theorem own_bit_factor (i : Site) (q : GPSMarks.Bias) (E : Set Config) (mE : MeasurableSet E)
    (free : ∀a b : Config,(∀j,j≠i → a j=b j) → (a∈E ↔ b∈E)) :
    (siteLaw q).real ({a : Config | a i=true} ∩ E) = q.val*(siteLaw q).real E := by
  let L : Set Site := {i}
  let T : Set Site := {j | j≠i}
  have dis : Disjoint L T := disjoint_left.mpr fun k a b => b (mem_singleton_iff.mp a)
  have ind : iIndepFun (fun j (a : Config) => a j) (siteLaw q) :=
    iIndepFun_infinitePi (P:=fun _ : Site => bernoulliMeasure true false q) (X:=fun _ => id) (fun _ => measurable_id)
  let singletonRead : Set (L → Bool) := {a | a ⟨i,mem_singleton i⟩=true}
  let fill (v : T → Bool) (j : Site) := if h : j≠i then v ⟨j,h⟩ else false
  have mf : Measurable fill := by
    apply Measurable.of_eval;intro j
    by_cases h : j≠i
    · simpa only [fill,dite_eq_left h] using measurable_pi_apply (⟨j,h⟩ : T)
    · simpa only [fill,dite_eq_right h] using (measurable_const (a:=false) : Measurable (fun _ : T → Bool => false))
  have mm : MeasurableSet singletonRead := by
    change MeasurableSet ((fun a : L → Bool => a ⟨i,mem_singleton i⟩) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply (⟨i,mem_singleton i⟩ : L)) (measurableSet_singleton true)
  have H := (ind.indepFun_set L T dis (fun j => measurable_pi_apply j)).measure_inter_preimage_eq_mul
    singletonRead (fill ⁻¹' E) mm (mf mE)
  have back : (fun a : Config => fun j : T => a j.val) ⁻¹' (fill ⁻¹' E) = E := by
    ext u;exact free _ _ (fun j ne => by simp [fill,ne])
  change siteLaw q ({a : Config | a i=true} ∩ ((fun a : Config => fun j : T => a j.val) ⁻¹' (fill ⁻¹' E))) =
    siteLaw q {a : Config | a i=true} * siteLaw q ((fun a : Config => fun j : T => a j.val) ⁻¹' (fill ⁻¹' E)) at H
  rw [back] at H
  have p : (siteLaw q).real {a : Config | a i=true}=q.val := by
    change (siteLaw q).real ((fun a : Config => a i) ⁻¹' {true})=_
    rw [← map_measureReal_apply (measurable_pi_apply i) (measurableSet_singleton true)]
    unfold siteLaw
    rw [Measure.infinitePi_map_eval,bernoulliMeasure_real_apply q (measurableSet_singleton true)]
    simp
  rw [measureReal_def,H,ENNReal.toReal_mul,← measureReal_def,p]
  rfl

theorem switched_factor (i : Site) (t : ℕ) (w : Config) (q : GPSMarks.Bias) :
    (siteLaw q).real ({a : Config | a i=true} ∩ {a | switchedCore i t w a}) =
      q.val*(siteLaw q).real {a | switchedCore i t w a} :=
  own_bit_factor i q _ ((measurable_const.prodMk measurable_id) (measurable_switched i t))
    (fun _ _ same => switched_local (fun _ _ => rfl) (fun j _ ne => same j ne))

#print axioms switched_factor
end KiwiLean.R404.Triangular.GPSLocal
