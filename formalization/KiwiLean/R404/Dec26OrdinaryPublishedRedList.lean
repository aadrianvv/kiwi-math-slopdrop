
import KiwiLean.R404.Dec26OrdinaryRedFromWholeTriple
import KiwiLean.R404.Dec26OrdinaryEnsembleFromList
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Literal one-way source join. GPS, §2.3 / CCK, Lemma 4.16: the
limiting quad state has a version measurable for the loop field. CCK,
Theorem 7.1: the displayed red list is a measurable observation of
(quad, loops), and the original full triple converges weakly.
No loop-from-quad decoder is needed. The cluster ensemble carries no
separate measurability premise: its padded ordered list determines it. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel tileCoordinateMeas tileCoordinateBorel
variable {Γ A E : Type*} [MeasurableSpace Γ] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] [Nonempty A] [StandardBorelSpace A]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def OrdinaryRedGraphList.of_published_red_list
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] (Q : Γ → A) (L : Γ → E) (ml : Measurable L)
    (Qzero : Γ → A) (mQ : Measurable[(inferInstance : MeasurableSpace E).comap L] Qzero)
    (qa : Q =ᵐ[ρ] Qzero)
    (loops : ℕ → Config → E) (quad : ℕ → Config → A)
    (V : ℕ → Set Site) (fv : ∀ n, (V n).Finite)
    (K : A × E → CartesianEnsemble)
    (src : ∀ (n:ℕ) (x:Config), FiniteListing (realTileBag (mesh_pos n) (V n ∩ {z | x z = true})
      ((fv n).subset inter_subset_left) (1/8)))
    (lim : ∀ x : A × E, FiniteListing (K x))
    (conn : ∀ x, ∀ C ∈ K x, IsPreconnected (C : Set (ℝ × ℝ)))
    (mr : ∀ n j, Measurable fun x => (src n x).padded cckPad j)
    (mg : ∀ j, Measurable fun x => (lim x).padded cckPad j)
    (B : Γ → (ℕ → TileCoordinate))
    (cb : ∀ᵐ z ∂ρ, B z = fun j => (lim (Q z,L z)).padded cckPad j)
    (weak : TendstoInDistribution (fun n (x:Config) => ((quad n x,loops n x),
      (fun j => (src n x).padded cckPad j))) atTop (fun z => ((Q z,L z),B z))
      (fun _ => siteLaw critical) ρ) :
    OrdinaryRedGraphList (ρ.map L) loops V fv := by
  classical
  let qua := Classical.choose mQ.exists_eq_measurable_comp
  have mq := (Classical.choose_spec mQ.exists_eq_measurable_comp).1
  have qeq := (Classical.choose_spec mQ.exists_eq_measurable_comp).2
  let mix (e : E) : A × E := (qua e,e)
  have mm : Measurable mix := mq.prodMk measurable_id
  apply OrdinaryRedGraphList.of_CCK_triple ρ Q L ml loops quad V fv (K ∘ mix)
    ((limit_bag_measurable K lim conn mg).comp mm) src (fun e => lim (mix e)) (fun e => conn (mix e))
    mr (fun j => (mg j).comp mm) B _ weak
  filter_upwards [qa,cb] with z hq hb
  have q : Q z = qua (L z) := hq.trans (congrFun qeq z)
  rw [hb,q]

#print axioms OrdinaryRedGraphList.of_published_red_list
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
