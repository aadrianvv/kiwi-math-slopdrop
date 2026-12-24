import KiwiLean.R411.NodalVariation
import KiwiLean.R411.TailCoefficient

/-! # The two versions of interpolation (7) from the nodal hypotheses

The derivative regularity needed here is a Lipschitz bound at order
r−1. No value of the next derivative is required.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Polynomial Filter NearLarge
open Spline (sigma D)
open scoped Topology

variable {m : ℕ} {z : Fin m → ℝ} {a B K r t : ℝ} {Y : ℝ → ℝ} {v : Fin m → ℝ}

theorem BaseData.central (h : BaseData z B r (mainPoly z K B a v) Y)
    (ha : |a| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (ht : 0 < t) (hb : t ≤ 2*B) :
    Interpolates z K B r t (Y t) := by
  by_cases hn : ∀ i, t ≠ z i
  · have he := rem_identity (p := mainPoly z K B a v) (Y := Y) z
      (tail_ne z h.positive h.order ht hn)
    rw [mainPoly_eval,tailPoly_eval,neg_mul,←sub_eq_add_neg] at he
    exact ⟨a,_,v,ha,h.rem_bound ht hb hn,hv,he⟩
  push Not at hn
  obtain ⟨i,rfl⟩ := hn
  refine ⟨a,0,v,ha,by norm_num,hv,?_⟩
  rw [h.match_nodes, mainPoly_eval,mul_zero,sub_zero]

theorem BaseData.near (h : BaseData z B r (mainPoly z K B a v) Y)
    (hv : ∀ i, |v i| ≤ 1) (i : Fin m) (hi : ∀ j, z i ≤ z j)
    (mean : ∑ j, z j = (m:ℝ)*B) (ht : 0 < t) (hu : t < z i) :
    Nonempty (Nodes.Interpolation z K B r t Y) := by
  have hh : ∃ j, B ≤ z j := by
    by_contra! h'
    have hlt : ∑ j, z j < ∑ _ : Fin m, B :=
      Finset.sum_lt_sum_of_nonempty ⟨i,Finset.mem_univ _⟩ fun j _ => h' j
    rw [mean, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlt
    exact hlt.false
  obtain ⟨j,hj⟩ := hh
  have hn := fun l => hu.trans_le (hi l)
  have he := h.derivative i ht hn
  obtain ⟨hp,hm⟩ := h.monotonicity i j hi
  refine ⟨⟨a,v,_,_,_,Set.Ioo 0 (z i),Ioo_mem_nhds ht hu,hj,hv,
    h.rem_bound ht (hu.le.trans (h.upper i)) (fun l => (hn l).ne),he.hasDerivAt,hp,hm,?_⟩⟩
  filter_upwards [Ioo_mem_nhds ht hu] with x hx
  have he' := rem_identity (p := mainPoly z K B a v) (Y := Y) z
    (tail_ne z h.positive h.order hx.1 (fun l => (hx.2.trans_le (hi l)).ne))
  rw [mainPoly_eval,tailPoly_eval,neg_mul,←sub_eq_add_neg] at he'
  exact he'

variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)}

def NormalizedLip (n k : ℕ) (Y : ℝ → ℝ) :=
  ∀ x ∈ Set.Icc 0 (2*scale n k), ∀ y ∈ Set.Icc 0 (2*scale n k),
    |iteratedDeriv (n-k-1) Y x - iteratedDeriv (n-k-1) Y y| ≤
      sigma n / (D n k * scale n k ^ (n-k)) * |x-y|

theorem nodal_interpolation (hk : k+1 < n) (grid : RootData n k u i)
    (inc : StrictMono u) (hq : Q u = normalizedQ n k)
    (smooth : ContDiff ℝ (n-k-1:ℕ) Y) (lip : NormalizedLip n k Y)
    (nodes : ∀ j, |Y (u j)| ≤ |normalizedV n k (u j)|) :
    (∀ t, 0 < t → t < u i → Nonempty (Nodes.Interpolation u k (scale n k) (n-k:ℕ) t Y)) ∧
    (|Y 0| ≤ 1 → ∀ t, 0 < t → t ≤ 2*scale n k →
      Interpolates u k (scale n k) (n-k:ℕ) t (Y t)) := by
  obtain ⟨v,hv,he⟩ := node_ratio nodes
  have hn : 0 < n := by omega
  have hk' : k < n := by omega
  have hb := scale_pos hk'
  have data : BaseData u (scale n k) (n-k:ℕ)
      (mainPoly u k (scale n k) (Y 0) v) Y := by
    refine ⟨grid.pos,grid.upper,inc.injective,?_,smooth,?_,?_,mainPoly_degree ..,?_,?_⟩
    · exact_mod_cast (show 0 < n-k by omega)
    · rw [tailScale_grid hk' hq]
      unfold sigma D
      positivity
    · rw [tailScale_grid hk' hq]
      exact lip
    · simp [mainPoly_eval]
    · intro j
      rw [mainPoly_node hk' grid.pos hq]
      exact he j
  have hi (j) : u i ≤ u j := by
    rcases eq_or_ne j i with rfl|hj
    · exact le_rfl
    exact (grid.first j hj).le
  exact ⟨fun _ ht hu => data.near hv i hi grid.mean ht hu,
    fun ha _ ht hu => data.central ha hv ht hu⟩

#print axioms nodal_interpolation
end KiwiLean.R411.Central
