import KiwiLean.R404.Dec23GPSHausdorffPorts
import KiwiLean.R404.Dec23GPSPhysicalParentCharge

/-! Continuum touching alone is not ruled out. On whole-child inclusion all
of the prelimit child sites lie in a small lattice collar of the proposed
parent. Combined with genuine separated critical parents, this charges the
entire child population to the two disjoint-open-arm test used in Fatou. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.GPSOwner
open GPSNetwork RecordCross

private theorem approximates {X:Type*} [MetricSpace X] {a b:NonemptyCompacts X} {r:ℝ}
    (d:dist a b<r) {x:X} (h:x∈a):∃y∈b,dist x y<r:=by
  exact exists_dist_lt_of_hausdorffDist_lt h d (hausdorffEDist_ne_top_of_nonempty_of_bounded
    a.nonempty b.nonempty a.isCompact.isBounded b.isCompact.isBounded)

theorem whole_collar {X J:Type*} [MetricSpace X] {l:Filter J}
    {A B:J→NonemptyCompacts X} {a b:NonemptyCompacts X} (ca:Tendsto A l (𝓝 a)) (cb:Tendsto B l (𝓝 b))
    (sub:a≤b) {e:ℝ} (pos:0<e):
    ∀ᶠ n in l,∀x∈A n,∃y∈B n,dist x y<e:=by
  filter_upwards [Metric.tendsto_nhds.mp ca (e/2) (by positivity),Metric.tendsto_nhds.mp cb (e/2) (by positivity)] with n h k x hx
  obtain ⟨p,hp,xp⟩:=approximates h hx
  obtain ⟨y,hy,py⟩:=approximates (show dist b (B n)<e/2 by rwa [dist_comm]) (sub hp)
  exact ⟨y,hy,(dist_triangle x p y).trans_lt (by linarith only [xp,py])⟩

theorem physical_collar {J:Type*} {l:Filter J} {R:J→ℝ} (rp:∀ᶠ n in l,0<R n)
    (C B:J→Set Site) (s:J→ℕ) {A P:J→NonemptyCompacts (ℝ×ℝ)} {a b:NonemptyCompacts (ℝ×ℝ)}
    (actual:∀ᶠ n in l,(A n:Set (ℝ×ℝ))=axialMesh (R n) '' C n ∧ (P n:Set (ℝ×ℝ))=axialMesh (R n) '' B n)
    (ca:Tendsto A l (𝓝 a)) (cb:Tendsto P l (𝓝 b)) (sub:a≤b)
    {e:ℝ} (ep:0<e) (room:∀ᶠ n in l,e≤((s n-1:ℕ):ℝ)/R n):
    ∀ᶠ n in l,∀x∈C n,∃y∈B n,y∈boxAround x (s n-1):=by
  filter_upwards [whole_collar ca cb sub ep,rp,actual,room] with n near pos eq wid x hx
  have xc:axialMesh (R n) x∈A n:=by change _∈(A n:Set (ℝ×ℝ));rw [eq.1];exact ⟨x,hx,rfl⟩
  obtain ⟨p,hp,d⟩:=near _ xc
  change p∈(P n:Set (ℝ×ℝ)) at hp;rw [eq.2] at hp
  obtain ⟨y,hy,rfl⟩:=hp
  rw [show dist (axialMesh (R n) x) (axialMesh (R n) y)=(latticeDist x y:ℝ)/R n from dist_scaledCoordinates pos _ _] at d
  refine ⟨y,hy,?_⟩
  change latticeDist x y≤s n-1
  exact_mod_cast (div_le_div_iff_of_pos_right pos).mp (d.le.trans wid)

theorem physical_span {J:Type*} {l:Filter J} {R:J→ℝ} (rp:∀ᶠ n in l,0<R n)
    (C:J→Set Site) (t:J→ℕ) {A:J→NonemptyCompacts (ℝ×ℝ)} {a:NonemptyCompacts (ℝ×ℝ)}
    (actual:∀ᶠ n in l,(A n:Set (ℝ×ℝ))=axialMesh (R n) '' C n) (ca:Tendsto A l (𝓝 a))
    {ρ:ℝ} (wide:∃u∈a,∃v∈a,2*ρ<dist u v) (room:∀ᶠ n in l,(t n:ℝ)/R n≤ρ):
    ∀ᶠ n in l,∃x∈C n,∃y∈C n,2*t n<latticeDist x y:=by
  obtain ⟨u,hu,v,hv,far⟩:=wide
  let e:=(dist u v-2*ρ)/3
  have ep:0<e:=by dsimp only [e];linarith
  filter_upwards [rp,actual,Metric.tendsto_nhds.mp ca e ep,room] with n pos eq h bound
  have rev:dist a (A n)<e:=by rwa [dist_comm]
  obtain ⟨s,hs,us⟩:=approximates rev hu
  obtain ⟨w,hw,vw⟩:=approximates rev hv
  change s∈(A n:Set (ℝ×ℝ)) at hs;change w∈(A n:Set (ℝ×ℝ)) at hw
  rw [eq] at hs hw;obtain ⟨x,hx,rfl⟩:=hs;obtain ⟨y,hy,rfl⟩:=hw
  have tri:=dist_triangle u (axialMesh (R n) x) v
  have tr:=dist_triangle (axialMesh (R n) x) (axialMesh (R n) y) v
  rw [dist_comm (axialMesh (R n) y) v] at tr
  rw [show dist (axialMesh (R n) x) (axialMesh (R n) y)=(latticeDist x y:ℝ)/R n from dist_scaledCoordinates pos _ _] at tr
  dsimp only [e] at us vw
  have large:((2*t n:ℕ):ℝ)/R n<(latticeDist x y:ℝ)/R n:=by
    push_cast;rw [mul_div_assoc];linarith only [far,us,vw,tri,tr,bound]
  refine ⟨x,hx,y,hy,?_⟩
  exact_mod_cast (div_lt_div_iff_of_pos_right pos).mp large

#print axioms physical_collar
#print axioms physical_span
end KiwiLean.R404.Triangular.GPSOwner
