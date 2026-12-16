import KiwiLean.R398.PerpendicularCrossing
import KiwiLean.R398.ArmDomain

/-! Crop or join literal finite triangular-lattice crossings. -/

namespace KiwiLean.R404.Triangular

open Set Relation
open scoped Classical
noncomputable section

def horizontalRect (x y : ℤ) (w h : ℕ) : Set Config :=
  {ω | ∃ l r : Site, l.1 = x ∧ r.1 = x+(w:ℤ) ∧ Walk (openSites ω ∩ axisRectangle x y w h) l r}

def verticalRect (x y : ℤ) (w h : ℕ) : Set Config :=
  {ω | ∃ b t : Site, b.2 = y ∧ t.2 = y+(h:ℤ) ∧ Walk (openSites ω ∩ axisRectangle x y w h) b t}

/-- A transverse crossing of the overlap stitches the two literal
horizontal crossings, including connecting to the original ends. -/
theorem horizontalRect_glue {x y : ℤ} {w v n h : ℕ} (hn : 0 < n) (hw : n ≤ w) (hv : n ≤ v)
    {ω : Config} (p : ω ∈ horizontalRect x y w h) (q : ω ∈ horizontalRect (x+((w-n:ℕ):ℤ)) y v h)
    (cross : ω ∈ verticalRect (x+((w-n:ℕ):ℤ)) y n h) :
    ω ∈ horizontalRect x y (w+(v-n)) h := by
  let o : ℤ := x+((w-n:ℕ):ℤ)
  let A := openSites ω ∩ axisRectangle x y w h
  let B := openSites ω ∩ axisRectangle o y v h
  let M := openSites ω ∩ axisRectangle o y n h
  let E := openSites ω ∩ axisRectangle x y (w+(v-n)) h
  obtain ⟨l,r,hL,hR,pp⟩ := p
  obtain ⟨l',r',hL',hR',qq⟩ := q
  obtain ⟨b,t,hD,hU,ww⟩ := cross
  change l'.1 = o at hL'
  change r'.1 = o+(v:ℤ) at hR'
  have pp' : Walk (A ∩ {z | Walk A l z}) l r :=
    pp.restrict_of_component (fun _ hz => hz)
  have qq' : Walk (B ∩ {z | Walk B r' z}) l' r' :=
    R398.Arm.walk_reverse ((R398.Arm.walk_reverse qq).restrict_of_component (fun _ hz => hz))
  have ho : o+(n:ℤ) = x+(w:ℤ) := by dsimp [o]; omega
  have hxo : x ≤ o := by dsimp [o]; omega
  have hEnd : o+(v:ℤ) = x+((w+(v-n):ℕ):ℤ) := by dsimp [o]; omega
  obtain ⟨a,c,ha,hc,u⟩ := pp'.crosses_coordinate_slab (by omega : o < o+(n:ℤ))
    (by omega : l.1 ≤ o) (by omega : o+(n:ℤ) ≤ r.1)
  obtain ⟨a',c',ha',hc',u'⟩ := qq'.crosses_coordinate_slab (by omega : o < o+(n:ℤ))
    hL'.le (by omega : o+(n:ℤ) ≤ r'.1)
  have hSub {S : Set Site} (hS : S ⊆ openSites ω ∩ {z : Site | z.2 ∈ Icc y (y+(h:ℤ))}) :
      S ∩ {z | o ≤ z.1 ∧ z.1 ≤ o+(n:ℤ)} ⊆ axisRectangle o y n h :=
    fun z hz => ⟨hz.2,(hS hz.1).2⟩
  have hSA : A ∩ {z | Walk A l z} ⊆ openSites ω ∩ {z : Site | z.2 ∈ Icc y (y+(h:ℤ))} :=
    fun _ hz => ⟨hz.1.1,hz.1.2.2⟩
  have hSB : B ∩ {z | Walk B r' z} ⊆ openSites ω ∩ {z : Site | z.2 ∈ Icc y (y+(h:ℤ))} :=
    fun _ hz => ⟨hz.1.1,hz.1.2.2⟩
  obtain ⟨z,hz,mz⟩ := perpendicular_walks_meet hn (hSub hSA) inter_subset_right ha hc hD hU u ww
  obtain ⟨z',hz',mz'⟩ := perpendicular_walks_meet hn (hSub hSB) inter_subset_right ha' hc' hD hU u' ww
  have inclA : A ⊆ E := by
    intro z hz
    refine ⟨hz.1,⟨⟨hz.2.1.1,?_⟩,hz.2.2⟩⟩
    have H : z.1 ≤ x+(w:ℤ) := hz.2.1.2
    change z.1 ≤ x+((w+(v-n):ℕ):ℤ)
    omega
  have inclB : B ⊆ E := by
    intro z hz
    refine ⟨hz.1,⟨⟨hxo.trans hz.2.1.1,?_⟩,hz.2.2⟩⟩
    exact hEnd ▸ hz.2.1.2
  have inclM : M ⊆ E := by
    intro z hz
    refine ⟨hz.1,⟨⟨hxo.trans hz.2.1.1,?_⟩,hz.2.2⟩⟩
    have hh : z.1 ≤ o+(n:ℤ) := hz.2.1.2
    change z.1 ≤ x+((w+(v-n):ℕ):ℤ)
    omega
  have wL : Walk A l z := hz.target_mem.1.2
  have wR : Walk B r' z' := hz'.target_mem.1.2
  exact ⟨l,r',hL,hR'.trans hEnd,
    (wL.mono inclA).trans (((R398.Arm.walk_reverse mz).trans mz').mono inclM |>.trans
      ((R398.Arm.walk_reverse wR).mono inclB))⟩

#print axioms horizontalRect_glue

end
end KiwiLean.R404.Triangular

