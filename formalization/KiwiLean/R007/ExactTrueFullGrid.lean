import KiwiLean.R007.ExactMeshPointwise
/-! Full finite comparison (including every early cut, both opposite
orientations and all late cuts) is bracketed by its finite *physical*
tests once the four original wing energies are good. No Gaussian,
large-n or stationarity assertion is used in this exact step. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
def oneTrueGrid {i:Type*}{L w v:ℕ}(M:ℝ)(q:Tilt)(lp:0<L)
    (x y:Fin L→ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ)(t:i→ℝ)(r:ℝ):Prop:=
  let δ:=sideOffset q L w v/sqrt M
  (r≤cutTolerance lp (contrastRow (x,y))/sqrt M+centeredSlope q L A B/sqrt M+δ) ∧
   ∀j,r≤realScaledRead M q L A B ((earlyEnd x y:ℝ)/(M*sqrt M)) δ (t j)

theorem one_grid_full_compare {i:Type*}{L w v J m:ℕ}{M ε ξ r:ℝ}(mp:0<M)(q:Tilt)(lp:0<L)
    (x y:Fin L→ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ){t:i→ℝ}(mesh:CutMesh M ξ L (min (L+w) (L+v)) J m t)
    (goodA:A∉meshBad (@genuineWing w q L) L J m (ε*(M*sqrt M)))
    (goodB:B∉meshBad (@genuineWing v q L) L J m (ε*(M*sqrt M)))
    (rn:0≤r)(fee:2*ε+ξ*|sideOffset q L w v/sqrt M|≤r):
    (oneTrueGrid M q lp x y A B t r→ orientedScaled M q lp x y A B) ∧
    (orientedScaled M q lp x y A B→ oneTrueGrid M q lp x y A B t (-r)):=by
  let δ:=sideOffset q L w v/sqrt M
  let e:=(earlyEnd x y:ℝ)/(M*sqrt M)
  obtain ⟨U,V⟩:= physical_mesh_sandwich mp q A B e δ mesh goodA goodB
  refine ⟨fun h=>⟨rn.trans h.1,U (fun j=>fee.trans (h.2 j))⟩,fun h=>⟨(neg_nonpos.mpr rn).trans h.1,?_⟩⟩
  intro j
  exact (neg_le_neg fee).trans (V h.2 j)

def twoTrueGrid {i:Type*}{L w v:ℕ}(M:ℝ)(q:Tilt)(lp:0<L)(x y:ArrayPair L)
    (A:ArrayPair w)(B:ArrayPair v)(t:i→ℝ)(r:ℝ):Prop:=
  oneTrueGrid M q lp x.1 y.1 A.1 B.1 t r ∧ oneTrueGrid M q lp y.2 x.2 B.2 A.2 t r

theorem true_original_grid_sandwich {i:Type*}{L w v J m:ℕ}{M ε ξ r:ℝ}(mp:0<M)(q:Tilt)(lp:0<L)
    (x y:ArrayPair L)(A:ArrayPair w)(B:ArrayPair v){t:i→ℝ}(mesh:CutMesh M ξ L (min (L+w) (L+v)) J m t)
    (ar:A.1∉meshBad (@genuineWing w q L) L J m (ε*(M*sqrt M)))
    (ac:A.2∉meshBad (@genuineWing w q L) L J m (ε*(M*sqrt M)))
    (br:B.1∉meshBad (@genuineWing v q L) L J m (ε*(M*sqrt M)))
    (bc:B.2∉meshBad (@genuineWing v q L) L J m (ε*(M*sqrt M)))
    (rn:0≤r)(fee:2*ε+ξ*|sideOffset q L w v/sqrt M|≤r)
    (fee':2*ε+ξ*|sideOffset q L v w/sqrt M|≤r):
    (twoTrueGrid M q lp x y A B t r→ rawAccept x y A B) ∧
    (rawAccept x y A B→ twoTrueGrid M q lp x y A B t (-r)):=by
  rw [actual_two_normalized_cuts mp q lp]
  have lr:=one_grid_full_compare mp q lp x.1 y.1 A.1 B.1 mesh ar br rn fee
  have sm:CutMesh M ξ L (min (L+v) (L+w)) J m t:=by simpa only [min_comm (L+v) (L+w)] using mesh
  have rl:=one_grid_full_compare mp q lp y.2 x.2 B.2 A.2 sm bc ac rn fee'
  exact ⟨fun h=>⟨lr.1 h.1,rl.1 h.2⟩,fun h=>⟨lr.2 h.1,rl.2 h.2⟩⟩
#print axioms true_original_grid_sandwich
end KiwiLean.R007.BlockFourier.MacroBridge

