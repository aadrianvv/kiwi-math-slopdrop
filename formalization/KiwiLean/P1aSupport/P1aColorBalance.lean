module

public import KiwiLean.P1aSupport.P1aTopologyBoundary
public import KiwiLean.P1aSupport.P1aThresholds

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

def colorStock {X C : Type*} [Fintype X] [DecidableEq C] (col : X→C) (i : C) : ℕ :=
  (Finset.univ.filter (fun x => col x=i)).card

theorem colorMass_sum_cells {P X C : Type*} [Fintype P] [Fintype X] [DecidableEq C]
    (col : X→C) (u : P→X→ℝ) (hu : ∀ x,∑ l,u l x=1) (i : C) :
    (∑ l,colorMass col (u l) i) = colorStock col i := by
  unfold colorMass colorStock
  rw [Finset.sum_comm]
  simp [hu]

theorem sum_colorStocks {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]
    (col : X→C) : ∑ i,colorStock col i=Fintype.card X := by
  have H := colored_sum col (fun (_ : X) => (1:ℝ))
  simp only [colorMass,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at H
  exact_mod_cast H

theorem colorMass_continuous {Z X C : Type*} [TopologicalSpace Z] [Fintype X] [DecidableEq C]
    (col : X→C) (u : Z→X→ℝ) (hu : ∀ x,Continuous (fun z => u z x)) (i : C) :
    Continuous (fun z => colorMass col (u z) i) :=
  continuous_finsetSum _ (fun x _ => hu x)

noncomputable def heavyDeviation {P X H L : Type*} [Fintype P] [Fintype X] [DecidableEq H]
    [DecidableEq L] (col : X→H⊕L) (u : P→X→ℝ) (l : P) (i : H) : ℝ :=
  colorMass col (u l) (.inl i) - (colorStock col (.inl i):ℝ)/Fintype.card P

noncomputable def lightMarkers {P X H L : Type*} [Fintype X] [Fintype L] [DecidableEq H]
    [DecidableEq L] (col : X→H⊕L) (u : P→X→ℝ) (cuts : L→ℕ) (r : ℕ) (l : P) (i : L) : ℝ :=
  marker (fun j => colorStock col (.inr j)) cuts (fun j => colorMass col (u l) (.inr j)) r i

theorem heavyDeviation_sum {P X H L : Type*} [Fintype P] [Nonempty P] [Fintype X]
    [DecidableEq H] [DecidableEq L] (col : X→H⊕L) (u : P→X→ℝ) (hu : ∀ x,∑ l,u l x=1) (i : H) :
    ∑ l,heavyDeviation col u l i=0 := by
  unfold heavyDeviation
  rw [Finset.sum_sub_distrib,colorMass_sum_cells col u hu]
  have hp : (Fintype.card P:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α := P)).ne'
  simp [Finset.sum_const,nsmul_eq_mul,mul_comm (Fintype.card P:ℝ),hp]

theorem lightMarkers_nonneg {P X H L : Type*} [Fintype X] [Fintype L] [DecidableEq H]
    [DecidableEq L] (col : X→H⊕L) (u : P→X→ℝ) (cuts : L→ℕ) (r : ℕ) (l : P) (i : L) :
    0≤lightMarkers col u cuts r l i := by
  unfold lightMarkers marker
  exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

theorem heavyDeviation_continuous {Z P X H L : Type*} [TopologicalSpace Z] [Fintype P]
    [Fintype X] [DecidableEq H] [DecidableEq L]
    (col : X→H⊕L) (u : Z→P→X→ℝ) (hu : ∀ l x,Continuous (fun z => u z l x))
    (l : P) (i : H) :
    Continuous (fun z => heavyDeviation col (u z) l i) :=
  (colorMass_continuous col _ (hu l) (.inl i)).sub continuous_const

theorem lightMarkers_continuous {Z P X H L : Type*} [TopologicalSpace Z] [Fintype X]
    [Fintype L] [DecidableEq H] [DecidableEq L]
    (col : X→H⊕L) (u : Z→P→X→ℝ) (hu : ∀ l x,Continuous (fun z => u z l x))
    (cuts : L→ℕ) (r : ℕ) (l : P) (i : L) :
    Continuous (fun z => lightMarkers col (u z) cuts r l i) := by
  unfold lightMarkers marker
  have hC (j : L) := colorMass_continuous col _ (hu l) (.inr j)
  have hc : Continuous (fun z => cappedMass (fun j : L => colorMass col (u z l) (.inr j))) :=
    continuous_finsetSum _ (fun j _ => (hC j).min continuous_const)
  exact ((hC i).sub continuous_const |>.max continuous_const).mul
    ((continuous_const.sub hc).max continuous_const)

/-- At a zero of the heavy and light tests the exact balanced allocation
has the requisite capped material in every cell. -/
theorem cap_of_zero_heavy_light {P X H L : Type*} [Fintype P] [Nonempty P] [Fintype X]
    [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
    (col : X→H⊕L) (u : P→X→ℝ) (cuts : L→ℕ) (r k : ℕ)
    (hu : u∈BalancedAlloc k) (hcard : Fintype.card X=Fintype.card P*k)
    (hHeavy : ∀ i,Fintype.card P≤colorStock col (.inl i))
    (hSlack : ∀ I : Finset L, I.card<r →
      (Fintype.card P:ℝ)*(∑ i∈I,excess (colorStock col (.inr i)) (cuts i)) ≤
      (∑ i : L,(colorStock col (.inr i):ℝ))-(Fintype.card P:ℝ)*(r:ℝ))
    (hD : ∀ l i, heavyDeviation col u l i=0)
    (hZ : ∀ l i, lightMarkers col u cuts r l i=0) :
    ∀ l, (Fintype.card H+r:ℕ) ≤ cappedMass (colorMass col (u l)) := by
  intro l
  let p := Fintype.card P
  let stock (i : L) := colorStock col (.inr i)
  let m (i : L) := colorMass col (u l) (.inr i)
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH (i : H) : colorMass col (u l) (.inl i)=(colorStock col (.inl i):ℝ)/p :=
    sub_eq_zero.mp (hD l i)
  have hx (i : H) : 1≤colorMass col (u l) (.inl i) := by
    rw [hH,le_div_iff₀ hp,one_mul]
    exact_mod_cast hHeavy i
  have hTotal : (p:ℝ)*(∑ i,m i)=∑ i,(stock i:ℝ) := by
    have Hsum := colored_sum col (u l)
    rw [Fintype.sum_sum_type,hu.2.2] at Hsum
    simp_rw [hH,←Finset.sum_div] at Hsum
    have HB := congrArg (fun z : ℕ => (z:ℝ)) (sum_colorStocks col)
    rw [Fintype.sum_sum_type,hcard,Nat.cast_add,Nat.cast_mul] at HB
    simp only [Nat.cast_sum] at HB
    have HH := congrArg (fun z : ℝ => z*p) Hsum
    change ((∑ i : H,(colorStock col (.inl i):ℝ))/(p:ℝ)+(∑ i,m i))*p=(k:ℝ)*p at HH
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at HH
    change (∑ i : H,(colorStock col (.inl i):ℝ))+(∑ i,(stock i:ℝ))=(p:ℝ)*k at HB
    linarith
  have hn (i : L) : 0≤m i := Finset.sum_nonneg fun x _ => (hu.1 l x).1
  have hL := zero_markers_supply_witnesses p r Fintype.card_pos stock cuts m hn hTotal hSlack (hZ l)
  unfold cappedMass
  rw [Fintype.sum_sum_type]
  rw [show (∑ i : H, min (colorMass col (u l) (.inl i)) 1) = (Fintype.card H:ℝ) by
    simp [min_eq_right (hx _)]]
  change ((Fintype.card H+r:ℕ):ℝ) ≤ (Fintype.card H:ℝ)+cappedMass m
  rw [Nat.cast_add]
  linarith

#print axioms cap_of_zero_heavy_light
end KiwiLean.P1a
