module

public import KiwiLean.P1aSupport.P1aColorBalance

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

/-- The test maps whose simultaneous zeros are supplied by the topological
part of the argument. Positive entries of the second array must be
supported on a face of the marker complex. -/
def MarkerTestHasZero {P V H L : Type*} [Fintype P] [Fintype L]
    [TopologicalSpace V] (e : P≃P) (r : ℕ) (cap : L→ℕ) : Prop :=
  ∀ A : SiteConfiguration P V → P → H → ℝ,
  ∀ B : SiteConfiguration P V → P → L → ℝ,
    (∀ l i, Continuous (fun v => A v l i)) →
    (∀ l i, Continuous (fun v => B v l i)) →
    (∀ v l i,A (relabelSite e v) l i=A v (e l) i) →
    (∀ v l i,B (relabelSite e v) l i=B v (e l) i) →
    (∀ v i,∑ l,A v l i=0) →
    (∀ v l i,0≤B v l i) →
    (∀ v l (I : Finset L), (∀ i∈I,0<B v l i) → I.card≤r-1) →
    (∀ v i (J : Finset P), (∀ l∈J,0<B v l i) → J.card≤cap i) →
    ∃ v, (∀ l i,A v l i=0) ∧ (∀ l i,B v l i=0)

/-- For positive light stocks below the number of cells, the thresholds
reduce the capped-point claim to the exact marker-test obstruction. -/
theorem capped_point_of_marker_test
    {P V X H L : Type*} [Fintype P] [Nonempty P] [Fintype X] [Fintype H] [Fintype L]
    [DecidableEq H] [DecidableEq L] [TopologicalSpace V]
    (e : P≃P) (col : X→H⊕L) (r k : ℕ) (hr : 0<r)
    (hp : 1<Fintype.card P) (hcard : Fintype.card X=Fintype.card P*k)
    (hHeavy : ∀ i,Fintype.card P≤colorStock col (.inl i))
    (hLightPos : ∀ i : L,0<colorStock col (.inr i))
    (hLightSmall : ∀ i : L,colorStock col (.inr i)<Fintype.card P)
    (hFeas : Fintype.card P*r≤∑ i : L,colorStock col (.inr i))
    (htop : ∀ cap : L→ℕ, (∀ i, cap i < Fintype.card P) →
        (∑ i,cap i)≤r*(Fintype.card P-1) → MarkerTestHasZero (V := V) (H := H) e r cap) :
    CappedPointProperty (V := V) e col (Fintype.card H+r) k := by
  intro F hF he
  let stock (i : L) := colorStock col (.inr i)
  obtain ⟨cuts,hcuts,hbudget,hslack⟩ :=
    light_color_thresholds hp stock hLightPos hLightSmall hFeas
  let A (v : SiteConfiguration P V) := heavyDeviation col (F v).val
  let B (v : SiteConfiguration P V) := lightMarkers col (F v).val cuts r
  have hc (l : P) (x : X) : Continuous (fun v => (F v).val l x) :=
    (continuous_apply x).comp ((continuous_apply l).comp (continuous_subtype_val.comp hF))
  have hAl (l : P) (i : H) : Continuous (fun v => A v l i) :=
    heavyDeviation_continuous col _ hc l i
  have hBl (l : P) (i : L) : Continuous (fun v => B v l i) :=
    lightMarkers_continuous col _ hc cuts r l i
  have hAe (v : SiteConfiguration P V) (l : P) (i : H) : A (relabelSite e v) l i=A v (e l) i := by
    unfold A
    rw [he]
    rfl
  have hBe (v : SiteConfiguration P V) (l : P) (i : L) : B (relabelSite e v) l i=B v (e l) i := by
    unfold B
    rw [he]
    rfl
  have hAs (v : SiteConfiguration P V) (i : H) : ∑ l,A v l i=0 :=
    heavyDeviation_sum col (F v).val (F v).property.2.1 i
  have hBn (v : SiteConfiguration P V) (l : P) (i : L) : 0≤B v l i :=
    lightMarkers_nonneg col (F v).val cuts r l i
  have nneg (v : SiteConfiguration P V) (l : P) (i : L) : 0≤colorMass col ((F v).val l) (.inr i) :=
    Finset.sum_nonneg fun x _ => ((F v).property.1 l x).1
  have hBr (v : SiteConfiguration P V) (l : P) (I : Finset L)
      (hI : ∀ i∈I,0<B v l i) : I.card≤r-1 := by
    have H := marker_row_cap stock cuts (fun i => colorMass col ((F v).val l) (.inr i)) r hr
      (nneg v l) hcuts I hI
    omega
  have hBc (v : SiteConfiguration P V) (i : L) (J : Finset P)
      (hJ : ∀ l∈J,0<B v l i) : J.card≤cuts i-1 := by
    have H := marker_column_cap stock cuts (fun l i => colorMass col ((F v).val l) (.inr i)) r i
      (hcuts i) (fun l => nneg v l i)
      (colorMass_sum_cells col (F v).val (F v).property.2.1 (.inr i)) J hJ
    omega
  have hcap (i : L) : cuts i-1<Fintype.card P :=
    (Nat.sub_le _ _).trans_lt ((hcuts i).2.trans_lt (hLightSmall i))
  obtain ⟨v,h0,h1⟩ := htop (fun i => cuts i-1) hcap hbudget A B hAl hBl hAe hBe hAs hBn hBr hBc
  exact ⟨v,cap_of_zero_heavy_light col (F v).val cuts r k (F v).property hcard hHeavy hslack h0 h1⟩

#print axioms capped_point_of_marker_test
end KiwiLean.P1a
