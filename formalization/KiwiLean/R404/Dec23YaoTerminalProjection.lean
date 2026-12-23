import KiwiLean.R404.Dec23GPSGateScores
import KiwiLean.R404.Dec23UnqualifiedAreaReads
/-! Chang-Long Yao, arXiv:2104.01211, Theorem 3.1 (negative clock only):
the finitely many clusters of a minimum diameter fully contained in a box
match in Hausdorff distance under the ordinary quad coupling. The theorem
below is the direct finite-probe extraction from such matching. Its
hypothesis is about supports, not their masses or multipoint sites.
The positive clock is not included in the cited theorem. -/
noncomputable section
namespace KiwiLean.R404.TerminalArea
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped ENNReal Topology Classical
variable {X Y ι J T:Type*} [MetricSpace X] [Fintype ι] [Fintype J]

theorem matched_components_read_all_terminals {l:Filter T}
    (loc:T→Y→X)(sites:T→J→Set Y)(C:T→J→NonemptyCompacts X)(A:J→NonemptyCompacts X)
    (literal:∀ᶠ n in l,∀j,(C n j:Set X)=loc n '' sites n j)
    (move:∀j,Tendsto (fun n=>C n j) l (𝓝 (A j)))
    (f:ι→X→ℝ)(cf:∀i,Continuous (f i))(nn:∀i x,0≤f i x)(r:ι→ℝ)
    (reg:∀i j,GPSGate.score (f i) (cf i) (A j)≠r i):
    ∀ᶠ n in l,∀S:Finset ι,
      (∃j:J,∀i∈S,({x:Y|f i (loc n x)<r i}∩sites n j).Nonempty) ↔
      ∃j:J,∀i∈S,GPSGate.score (f i) (cf i) (A j)<r i:=by
  filter_upwards [GPSGate.center_gates loc sites C A literal move f cf nn r reg] with n hit S
  exact exists_congr fun j=>forall_congr' fun i=>forall_congr' fun _=>hit i j

theorem finite_signed_probe_from_matched_supports {l:Filter T}
    (loc:T→Y→X)(sites:T→J→Set Y)(C:T→J→NonemptyCompacts X)(A:J→NonemptyCompacts X)
    (literal:∀ᶠ n in l,∀j,(C n j:Set X)=loc n '' sites n j)
    (move:∀j,Tendsto (fun n=>C n j) l (𝓝 (A j)))
    (f:ι→X→ℝ)(cf:∀i,Continuous (f i))(nn:∀i x,0≤f i x)(r:ι→ℝ)
    (reg:∀i j,GPSGate.score (f i) (cf i) (A j)≠r i)
    {m w:T→ι→ℝ}{M W:ι→ℝ}(μm:∀i,Tendsto (fun n=>m n i) l (𝓝 (M i)))
    (μw:∀i,Tendsto (fun n=>w n i) l (𝓝 (W i))){φ:ℝ→ℝ}(hc:Continuous φ)(keep:Finset ι→Bool):
    Tendsto (fun n=>measuredProbe (fun S:Finset ι=>∃j:J,∀i∈S,({x:Y|f i (loc n x)<r i}∩sites n j).Nonempty) (m n) (w n) φ keep) l
    (𝓝 (measuredProbe (fun S:Finset ι=>∃j:J,∀i∈S,GPSGate.score (f i) (cf i) (A j)<r i) M W φ keep)):=by
  apply measuredProbe_tendsto hc keep _ μm μw
  exact fun S=>(matched_components_read_all_terminals loc sites C A literal move f cf nn r reg).mono
    fun _ e=>e S

#print axioms matched_components_read_all_terminals
#print axioms finite_signed_probe_from_matched_supports
end KiwiLean.R404.TerminalArea
end
