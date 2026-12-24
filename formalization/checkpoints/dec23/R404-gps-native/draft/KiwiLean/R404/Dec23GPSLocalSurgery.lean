import KiwiLean.R404.Dec23GPSMesoscopicSwitch
import KiwiLean.R404.Dec23GPSExteriorReplacement
import KiwiLean.R404.Dec23GPSCenteredDeveloping

/-! Switch surgery in an arbitrary physical domain. Everywhere beyond a
specified marked box the background may already have been modified by
other switches. This is what permits one common assertion for all states
of an arbitrary finite network, rather than a union per state. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

theorem origin_dist_moved (i z:Site):latticeDist i (i+z)=latticeDist 0 z := by
  simpa only [add_zero] using latticeDist_add_left i 0 z

theorem shifted_walk (S:Set Site) (i x y:Site) :
    Walk S x y ↔ Walk ((fun v:Site=>i+v) ⁻¹' S) (-i+x) (-i+y) := by
  constructor
  · intro W
    exact W.add_left (-i) (fun z hz=>by change i+(-i+z)∈S;simpa only [add_neg_cancel_left] using hz)
  · intro W
    simpa only [add_neg_cancel_left] using W.add_left i (V:=S) (fun _ hz=>hz)

theorem switch_in_domain {D E:Set Site} {i x y:Site} {r t:ℕ} (u:Config) (four:physicalArms i t u)
    (wide:r+1+1<t) (sealed:¬∃w:Nolin.MixedWord 5,shiftConfig i u∈Nolin.relaxedEvent w (r+1) t)
    (b state:Bool)
    (exterior:∀z,z∉boxAround i r→(z∈D↔z∈E))
    (point:∀v∈boxAround 0 t,(i+v∈D↔Function.update (shiftConfig i u) 0 state v=b))
    (disk:∀v∈boxAround 0 t,(i+v∈E↔(if v∈boxAround 0 r then state else shiftConfig i u v)=b))
    (xout:t≤latticeDist i x) (yout:t≤latticeDist i y) : Walk D x y ↔ Walk E x y := by
  have arm:physicalArms 0 t (shiftConfig i u):=(physical_shift i 0 t u).mp (by simpa only [add_zero] using four)
  have tr (z:Site):latticeDist 0 (-i+z)=latticeDist i z := by
    rw [←origin_dist_moved i,add_neg_cancel_left]
  apply exterior_replacement (z:=i) (t:=t) (fun z h=>exterior z (fun hin=>by
    have rr:latticeDist i z≤r:=hin;omega)) ?_ xout yout
  intro a d ha hd
  rw [shifted_walk (D∩boxAround i t) i,shifted_walk (E∩boxAround i t) i]
  have moved:∀v:Site,i+v∈boxAround i t↔v∈boxAround 0 t:=fun v=>by
    change latticeDist i (i+v)≤t ↔ latticeDist 0 v≤t;rw [origin_dist_moved]
  have first:(fun v:Site=>i+v) ⁻¹' (D∩boxAround i t)=
      {z|z∈boxAround 0 t ∧ Function.update (shiftConfig i u) 0 state z=b}:=by
    ext z;change (i+z∈D ∧ i+z∈boxAround i t) ↔ _
    rw [moved];constructor
    · exact fun h=>⟨h.2,(point z h.2).mp h.1⟩
    · exact fun h=>⟨(point z h.1).mpr h.2,h.1⟩
  have second:(fun v:Site=>i+v) ⁻¹' (E∩boxAround i t)=
      {z|z∈boxAround 0 t ∧ (if z∈boxAround 0 r then state else shiftConfig i u z)=b}:=by
    ext z;change (i+z∈E ∧ i+z∈boxAround i t) ↔ _
    rw [moved];constructor
    · exact fun h=>⟨h.2,(disk z h.2).mp h.1⟩
    · exact fun h=>⟨(disk z h.1).mpr h.2,h.1⟩
  rw [first,second]
  exact single_vs_painted_disk arm wide sealed b state ((tr a).trans ha) ((tr d).trans hd)

#print axioms switch_in_domain
end KiwiLean.R404.Triangular.GPSLocal
