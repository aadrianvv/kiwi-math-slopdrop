import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Tactic

/-! A continuous same-cluster wire score on an *unlabelled*, possibly empty,
Hausdorff ensemble. The score is a minimum of the maximum of the two
port-to-cluster distances, capped above. A single compact cluster witnesses
both incidences: two neighboring but distinct clusters are never identified.
The deterministic cap is added in the scalar range, so no fictitious
geometric cluster, nonemptiness assumption, or tie breaking is needed. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped Topology Classical
namespace KiwiLean.R404.GPSWire
variable {E:Type*} [MetricSpace E]
abbrev Piece (E:Type*) [MetricSpace E]:=NonemptyCompacts E
abbrev Ensemble (E:Type*) [MetricSpace E]:=Compacts (Piece E)
abbrev Data (E:Type*) [MetricSpace E]:=(E×E)×Ensemble E

def cost (p:E×E) (S:Piece E):ℝ:=max (infDist p.1 S) (infDist p.2 S)
theorem cont_cost:Continuous (fun d:(E×E)×Piece E=>cost d.1 d.2) := by
  let f:((E×E)×Piece E)→(E×Piece E):=fun d=>(d.1.1,d.2)
  let g:((E×E)×Piece E)→(E×Piece E):=fun d=>(d.1.2,d.2)
  have f1:Continuous f := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have g1:Continuous g := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have H:Continuous (fun p:E×Piece E=>infDist p.1 (p.2:Set E)) :=
    (NonemptyCompacts.lipschitz_infDist (α:=E)).continuous
  let dstr:E×Piece E→ℝ:=fun p=>infDist p.1 (p.2:Set E)
  change Continuous (fun q=>max ((dstr ∘ f) q) ((dstr ∘ g) q))
  apply Continuous.max
  · exact H.comp f1
  · exact H.comp g1

theorem cont_cost_single (p:E×E):Continuous (cost p) := by
  have H:Continuous (fun S:Piece E=>(p,S)):=continuous_const.prodMk continuous_id
  change Continuous ((fun d:(E×E)×Piece E=>cost d.1 d.2) ∘ (fun S:Piece E=>(p,S)))
  exact (cont_cost (E:=E)).comp H
def values (p:Data E):Compacts ℝ:=p.2.map (cost p.1) (cont_cost_single p.1)
theorem cont_values:Continuous (values (E:=E)) := by
  let g:Data E→Piece E→ℝ:=fun p S=>cost p.1 S
  have K:Continuous (fun z:Data E×Piece E=>(z.1.1,z.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have M:Continuous g.uncurry:=by
    change Continuous ((fun d:(E×E)×Piece E=>cost d.1 d.2) ∘ (fun z:Data E×Piece E=>(z.1.1,z.2)))
    exact (cont_cost (E:=E)).comp K
  exact Continuous.compacts_map' (f:=fun p:Data E=>p.2) (g:=g) continuous_snd M

def capped (L:ℝ) (p:Data E):NonemptyCompacts ℝ :=
  ⟨values p⊔{L},⟨L,Or.inr (mem_singleton L)⟩⟩

theorem cont_capped (L:ℝ):Continuous (capped (E:=E) L):=by
  apply NonemptyCompacts.isEmbedding_toCompacts.continuous_iff.mpr
  change Continuous (fun p:Data E => values p⊔({L}:Compacts ℝ))
  exact cont_values.sup continuous_const

def score (L:ℝ) (p:Data E):ℝ:=infDist (0:ℝ) (capped L p:Set ℝ)

theorem cont_score (L:ℝ):Continuous (score (E:=E) L) :=
  (NonemptyCompacts.lipschitz_infDist_const (0:ℝ)).continuous.comp (cont_capped L)

theorem score_le_cost (L:ℝ) (p:Data E) (S:Piece E) (member:S∈p.2):score L p≤cost p.1 S:=by
  have H:cost p.1 S∈capped L p:=Or.inl ⟨S,member,rfl⟩
  have h:=infDist_le_dist_of_mem (x:=(0:ℝ)) H
  have nn:0≤cost p.1 S:=le_max_of_le_left infDist_nonneg
  simpa only [score,dist_zero_left,Real.norm_eq_abs,abs_of_nonneg nn] using h

theorem score_lt_iff (L r:ℝ) (guard:r≤L) (p:Data E):
    score L p<r ↔ ∃S∈p.2,infDist p.1.1 S<r ∧ infDist p.1.2 S<r :=by
  constructor
  · intro small
    obtain ⟨v,hv,lt⟩:=(infDist_lt_iff (capped L p).nonempty).mp small
    rw [dist_zero_left,Real.norm_eq_abs] at lt
    have vr:v<r:=(le_abs_self v).trans_lt lt
    rcases (show v∈values p ∨ v∈({L}:Set ℝ) from hv) with ⟨S,hs,eq⟩|top
    · exact ⟨S,hs,max_lt_iff.mp (show cost p.1 S<r from eq.trans_lt vr)⟩
    · exact (guard.not_gt ((mem_singleton_iff.mp top) ▸ vr)).elim
  · rintro ⟨S,hs,u,v⟩;exact (score_le_cost L p S hs).trans_lt (max_lt u v)

theorem score_hits_open_ports (L r:ℝ) (guard:r≤L) (p:Data E):
    score L p<r ↔ ∃S∈p.2,(∃u∈S,dist p.1.1 u<r) ∧ (∃v∈S,dist p.1.2 v<r) :=by
  rw [score_lt_iff L r guard p]
  exact ⟨fun ⟨S,h,a,b⟩=>⟨S,h,(infDist_lt_iff S.nonempty).mp a,(infDist_lt_iff S.nonempty).mp b⟩,
    fun ⟨S,h,a,b⟩=>⟨S,h,(infDist_lt_iff S.nonempty).mpr a,(infDist_lt_iff S.nonempty).mpr b⟩⟩

/-- Mesh-collar squeeze and varying ports: no enumeration or bijection
between the clusters at successive mesh sizes is required. -/
theorem wire_event_stable {J:Type*} {l:Filter J} {P:J→Data E} {p:Data E}
    (matchE:Tendsto P l (𝓝 p)) (L ρ:ℝ) (guard:ρ≤L) (regular:score L p≠ρ)
    (raw:J→Prop) {low high:J→ℝ} (lwidth:Tendsto low l (𝓝 ρ)) (hwidth:Tendsto high l (𝓝 ρ))
    (mesh:∀ᶠ n in l,(score L (P n)<low n → raw n) ∧ (raw n → score L (P n)≤high n)) :
    ∀ᶠ n in l,raw n ↔ ∃S∈p.2,(∃u∈S,dist p.1.1 u<ρ) ∧ (∃v∈S,dist p.1.2 v<ρ) :=by
  have move:=((cont_score L).tendsto p).comp matchE
  have cut:=score_hits_open_ports L ρ guard p
  rcases regular.lt_or_gt with below|above
  · filter_upwards [mesh,move.eventually_lt lwidth below] with n H lt
    exact iff_of_true (H.1 lt) (cut.mp below)
  · filter_upwards [mesh,hwidth.eventually_lt move above] with n H lt
    exact iff_of_false (fun h=>lt.not_ge (H.2 h)) (fun h=>above.not_gt (cut.mpr h))

#print axioms cont_score
#print axioms wire_event_stable
end KiwiLean.R404.GPSWire
