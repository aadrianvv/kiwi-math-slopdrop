import KiwiLean.R404.Dec23GPSOwnerStability

/-! A canonical child assignment exists and is eventually attained even
without picking a parent label subsequence. Only parents in the child's
specified local patch compete; touching at isolated points is irrelevant. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace
open scoped Topology Classical
namespace KiwiLean.R404.GPSOwner
variable {X J K I P:Type*} [MetricSpace X] [Finite J] [Finite I]
theorem in_patch {l:Filter K} [NeBot l] (A:K→I→NonemptyCompacts X) (B:K→J→NonemptyCompacts X)
    (a:I→NonemptyCompacts X) (b:J→NonemptyCompacts X)
    (la:∀i,Tendsto (fun n=>A n i) l (𝓝 (a i))) (lb:∀j,Tendsto (fun n=>B n j) l (𝓝 (b j)))
    (patch:J→P) (side:I→P) (owner:K→I→J)
    (pre:∀ᶠ n in l,∀i,patch (owner n i)=side i ∧ A n i≤B n (owner n i))
    (unique:∀i j k,patch j=side i→patch k=side i→a i≤b j→a i≤b k→j=k):
    ∃σ:I→J,(∀i,patch (σ i)=side i ∧ a i≤b (σ i)) ∧
      (∀γ:I→J,(∀i,patch (γ i)=side i ∧ a i≤b (γ i))→γ=σ) ∧ ∀ᶠ n in l,owner n=σ:=by
  have wrong:∀ᶠ n in l,∀i j, (¬a i≤b j)→¬A n i≤B n j:=by
    apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
    by_cases H:a i≤b j
    · exact Eventually.of_forall (fun _ neg=>(neg H).elim)
    · exact (no_false_parent (la i) (lb j) H).mono (fun _ h _=>h)
  have every:∀ᶠ n in l,∀i,patch (owner n i)=side i ∧ a i≤b (owner n i):=by
    filter_upwards [pre,wrong] with n use stale
    intro i;refine ⟨(use i).1,?_⟩;by_contra no
    exact stale i _ no (use i).2
  obtain ⟨k,earlier⟩:=every.exists
  let σ:=owner k
  have alone:∀γ:I→J,(∀i,patch (γ i)=side i ∧ a i≤b (γ i))→γ=σ:=by
    intro γ h;funext i
    exact unique i _ _ (h i).1 (earlier i).1 (h i).2 (earlier i).2
  exact ⟨σ,earlier,alone,every.mono (fun n ok=>alone (owner n) ok)⟩

#print axioms in_patch
end KiwiLean.R404.GPSOwner
