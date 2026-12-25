import KiwiLean.R007.ExactMacroRealGrid
/-! For all finite late tests, the actual real-query partition cut
is the linear interpolant of the two neighboring INTEGER cuts. One
integer-mesh event thus controls every real/mesh comparison without
paying a second fractional-cell exceptional probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
theorem actual_mesh_controls_pair {Ω:Type*}{s:ℕ}(F:Ω→Fin s→ℝ)(L J m:ℕ){e:ℝ}{z:Ω}
    (good:z∉meshBad F L J m e)(j k:ℕ)(hj:j≤J)(hk:k≤J)(h₁:j≤k+m)(h₂:k≤j+m):
     |cutRead L k (F z)-cutRead L j (F z)|<e:=by
  by_cases a:j≤k
  · exact lt_of_not_ge (fun bad=>good ⟨j,k,a,hk,by omega,bad⟩)
  · rw[abs_sub_comm];exact lt_of_not_ge (fun bad=>good ⟨k,j,by omega,hj,by omega,bad⟩)

theorem real_interpolant {w:ℕ}(L j:ℕ)(x:ℝ)(lo:(j:ℝ)≤x)(hi:x≤(j:ℝ)+1)(v:Fin w→ℝ):
    realCut L x v=(1-(x-j))*cutRead L j v+(x-j)*cutRead L (j+1) v:=by
  have E:cutRead L (j+1) v=cutRead L j v+slopeRead L j v:=by
    simp only [cut_read_prefix,sum_range_succ]
  rw[affine_cell L j x lo hi v,E];ring

theorem interpolate_integer_mesh {Ω:Type*}{w:ℕ}(F:Ω→Fin w→ℝ)(L J m:ℕ){e:ℝ}{z:Ω}
    (good:z∉meshBad F L J m e)(j k:ℕ)(x:ℝ)(lo:(j:ℝ)≤x)(hi:x≤(j:ℝ)+1)
    (hj:j+1≤J)(hk:k≤J)(h₁:j+1≤k+m)(h₂:k≤j+m):
    |realCut L x (F z)-cutRead L k (F z)|≤e:=by
  let t:=x-(j:ℝ)
  have h0:0≤t:=sub_nonneg.mpr lo
  have h1:0≤1-t:=by dsimp only[t];linarith only[hi]
  have A:|cutRead L j (F z)-cutRead L k (F z)|≤e:=
      (actual_mesh_controls_pair F L J m good k j hk (by omega) h₂ (by omega)).le
  have B:|cutRead L (j+1) (F z)-cutRead L k (F z)|≤e:=
      (actual_mesh_controls_pair F L J m good k (j+1) hk hj (by omega) h₁).le
  have E:realCut L x (F z)-cutRead L k (F z)=
     (1-t)*(cutRead L j (F z)-cutRead L k (F z))+t*(cutRead L (j+1) (F z)-cutRead L k (F z)):=by
    rw[real_interpolant L j x lo hi];change (1-t)*_+t*_-_=_;ring
  rw[E];apply (abs_add_le _ _).trans
  rw[abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg h1]
  calc _≤(1-t)*e+t*e:=add_le_add (mul_le_mul_of_nonneg_left A h1) (mul_le_mul_of_nonneg_left B h0)
       _=e:=by ring

theorem scaled_contrast_error {s tol step:ℝ}(sp:0<s)(t k δ off X Y U V:ℝ)
    (xu:|X-U|≤tol)(yv:|Y-V|≤tol)(dist:|t-k|≤step):
    |(off+(X-Y)/s+t*δ)-(off+(U-V)/s+k*δ)|≤2*tol/s+step*|δ|:=by
  have A:(off+(X-Y)/s+t*δ)-(off+(U-V)/s+k*δ)=((X-U)-(Y-V))/s+(t-k)*δ:=by ring
  have B:|(X-U)-(Y-V)|≤2*tol:=(abs_sub _ _).trans (by linarith only[xu,yv])
  rw [A];apply (abs_add_le _ _).trans
  rw[abs_div,abs_of_pos sp,abs_mul]
  exact add_le_add (div_le_div_of_nonneg_right B sp.le) (mul_le_mul_of_nonneg_right dist (abs_nonneg _))
#print axioms interpolate_integer_mesh
#print axioms scaled_contrast_error
end KiwiLean.R007.BlockFourier.MacroBridge
