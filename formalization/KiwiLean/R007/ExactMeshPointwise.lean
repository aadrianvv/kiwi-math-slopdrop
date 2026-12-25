import KiwiLean.R007.ExactRealMeshFromInteger
import KiwiLean.R007.ExactNormalizedAllComparison
/-! Pair the normalized finite integer cuts with real macroscopic grid
tests on the same pair of actual geometric wings. The genuine finite
energy good event controls every cut in both directions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
noncomputable def realScaledRead {w v:ℕ}(M:ℝ)(q:Tilt)(L:ℕ)
    (A:Fin w→ℕ)(B:Fin v→ℕ)(e δ t:ℝ):ℝ:=
  e + (realCut L (M*t) (genuineWing q L A)-realCut L (M*t) (genuineWing q L B))/(M*sqrt M)+t*δ

def intScaledRead {w v:ℕ}(M:ℝ)(q:Tilt)(L:ℕ)
    (A:Fin w→ℕ)(B:Fin v→ℕ)(e δ:ℝ)(k:ℕ):ℝ:=
  e+centerLateRead q L k A B/(M*sqrt M)+(k/M)*δ

theorem real_integer_scaled_close {w v:ℕ}{M ε ξ:ℝ}(mp:0<M)(q:Tilt)(L J m k:ℕ)
    (A:Fin w→ℕ)(B:Fin v→ℕ)(e δ t:ℝ)(goodA:A∉meshBad (@genuineWing w q L) L J m (ε*(M*sqrt M)))
    (goodB:B∉meshBad (@genuineWing v q L) L J m (ε*(M*sqrt M)))
    (tp:0≤M*t)(tJ:⌊M*t⌋₊+1≤J)(kJ:k≤J)(near:|M*t-k|+1≤(m:ℝ))(dist:|t-k/M|≤ξ):
    |realScaledRead M q L A B e δ t-intScaledRead M q L A B e δ k|≤2*ε+ξ*|δ|:=by
  let j:=⌊M*t⌋₊
  have a:(j:ℝ)≤M*t:=Nat.floor_le tp
  have b:M*t≤(j:ℝ)+1:=(Nat.lt_floor_add_one _).le
  have c₁:(j:ℝ)+1≤(k:ℝ)+m:=by linarith only[a,near,(le_abs_self (M*t-k))]
  have c₂:(k:ℝ)≤(j:ℝ)+m:=by linarith only[b,near,(neg_le_abs (M*t-k))]
  have h₁:j+1≤k+m:=by exact_mod_cast c₁
  have h₂:k≤j+m:=by exact_mod_cast c₂
  have V:=scaled_contrast_error (tol:=ε*(M*sqrt M)) (step:=ξ) (mul_pos mp (sqrt_pos.mpr mp)) t (k/M) δ e _ _ _ _
    (interpolate_integer_mesh _ L J m goodA j k (M*t) a b tJ kJ h₁ h₂)
    (interpolate_integer_mesh _ L J m goodB j k (M*t) a b tJ kJ h₁ h₂) dist
  calc _≤_:=V
       _=2*ε+ξ*|δ|:=by field_simp [mp.ne',(sqrt_pos.mpr mp).ne']

structure CutMesh {i:Type*}(M ξ:ℝ)(L H J m:ℕ)(t:i→ℝ):Prop where
  bound:H≤J
  grid:∀j,0≤M*t j ∧ ⌊M*t j⌋₊+1≤J
  cover:∀k,L<k→k≤H→∃j,|M*t j-k|+1≤(m:ℝ) ∧ |t j-k/M|≤ξ
  reverse:∀j,∃k:ℕ,L<k ∧ k≤H ∧ |M*t j-k|+1≤(m:ℝ) ∧ |t j-k/M|≤ξ

theorem physical_mesh_sandwich {i:Type*}{w v:ℕ}{M ε ξ:ℝ}(mp:0<M)(q:Tilt){L J m:ℕ}
    (A:Fin w→ℕ)(B:Fin v→ℕ)(e δ:ℝ){t:i→ℝ}(mesh:CutMesh M ξ L (min (L+w) (L+v)) J m t)
    (goodA:A∉meshBad (@genuineWing w q L) L J m (ε*(M*sqrt M)))
    (goodB:B∉meshBad (@genuineWing v q L) L J m (ε*(M*sqrt M))):
    let U:=fun j=>realScaledRead M q L A B e δ (t j)
    let P:=∀k:ℕ,L<k→k≤min (L+w) (L+v)→0 ≤ intScaledRead M q L A B e δ k
    let r:=2*ε+ξ*|δ|
    ((∀j,r≤U j)→P) ∧ (P→∀j,-r≤U j):=by
  intro U P r
  have near(k:ℕ)(j:i)(hk:k≤min (L+w) (L+v))(s:|M*t j-k|+1≤(m:ℝ))(d:|t j-k/M|≤ξ):
      |U j-intScaledRead M q L A B e δ k|≤r:=
    real_integer_scaled_close mp q L J m k A B e δ (t j) goodA goodB (mesh.grid j).1 (mesh.grid j).2 (hk.trans mesh.bound) s d
  constructor
  · intro h k lo hi
    obtain ⟨j,s,d⟩:=mesh.cover k lo hi
    linarith only[(abs_le.mp (near k j hi s d)).2,h j]
  · intro h j
    obtain ⟨k,lo,hi,s,d⟩:=mesh.reverse j
    linarith only[(abs_le.mp (near k j hi s d)).1,h k lo hi]
#print axioms physical_mesh_sandwich
end KiwiLean.R007.BlockFourier.MacroBridge

