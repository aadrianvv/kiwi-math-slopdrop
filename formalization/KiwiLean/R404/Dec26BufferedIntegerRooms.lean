import KiwiLean.R404.Dec26LocalTranslatedRead
import KiwiLean.R404.Dec25CorridorCommonStarRooms

/-! Digitizations of separate local rooms may be shifted independently
to bound a single query. Only the exact lattice laws of the individual
shifted bounds, never a translated multi-query law, will be used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology

def rectPad (a b:ℝ×ℝ)(e:ℝ):Set (ℝ×ℝ):=
  Ioo (a.1-e) (b.1+e) ×ˢ Ioo (a.2-e) (b.2+e)

def BufferedRoom (R:ℕ→ℝ)(D:ℕ→Set Site)(a b:ℝ×ℝ):Prop:=
  ∀e:ℝ,0<e→∀ᶠ n in atTop,axialAt (R n) ⁻¹' rectPad a b (-e)⊆D n ∧ D n⊆axialAt (R n) ⁻¹' rectPad a b e

private theorem pad_mono {a b c d:ℝ×ℝ}{u v:ℝ}
    (l:c.1-v≤a.1-u)(r:b.1+u≤d.1+v)(ll:c.2-v≤a.2-u)(rr:b.2+u≤d.2+v):
    rectPad a b u⊆rectPad c d v:=by
  rintro z ⟨⟨zl,zr⟩,zll,zrr⟩
  exact ⟨⟨l.trans_lt zl,zr.trans_le r⟩,ll.trans_lt zll,zrr.trans_le rr⟩

theorem nested_buffered {R:ℕ→ℝ}{A B:ℕ→Set Site}{a b c d:ℝ×ℝ}
    (la:BufferedRoom R A a b)(ub:BufferedRoom R B c d)
    (x:c.1<a.1)(xr:b.1<d.1)(y:c.2<a.2)(yr:b.2<d.2):
    ∀ᶠ n in atTop,A n⊆B n:=by
  let e:=min (min (a.1-c.1) (d.1-b.1)) (min (a.2-c.2) (d.2-b.2)) / 3
  have ep:0<e:=div_pos (lt_min (lt_min (sub_pos.mpr x) (sub_pos.mpr xr)) (lt_min (sub_pos.mpr y) (sub_pos.mpr yr))) (by norm_num)
  have ex:3*e≤a.1-c.1:=by dsimp only [e];linarith only [(min_le_left (min (a.1-c.1) (d.1-b.1)) (min (a.2-c.2) (d.2-b.2))).trans (min_le_left ..)]
  have er:3*e≤d.1-b.1:=by dsimp only [e];linarith only [(min_le_left (min (a.1-c.1) (d.1-b.1)) (min (a.2-c.2) (d.2-b.2))).trans (min_le_right ..)]
  have ey:3*e≤a.2-c.2:=by dsimp only [e];linarith only [(min_le_right (min (a.1-c.1) (d.1-b.1)) (min (a.2-c.2) (d.2-b.2))).trans (min_le_left ..)]
  have et:3*e≤d.2-b.2:=by dsimp only [e];linarith only [(min_le_right (min (a.1-c.1) (d.1-b.1)) (min (a.2-c.2) (d.2-b.2))).trans (min_le_right ..)]
  have fit:rectPad a b e⊆rectPad c d (-e):=pad_mono (by linarith only [ex,ep]) (by linarith only [er,ep]) (by linarith only [ey,ep]) (by linarith only [et,ep])
  filter_upwards [la e ep,ub e ep] with n L U
  exact L.2.trans ((preimage_mono fit).trans U.1)

theorem axial_add (R:ℝ)(j i:Site):axialAt R (j+i)=axialAt R j+axialAt R i:=by
  apply Prod.ext <;> simp [axialAt,add_div]
theorem axial_sub (R:ℝ)(j i:Site):axialAt R (j-i)=axialAt R j-axialAt R i:=by
  apply Prod.ext <;> simp [axialAt,sub_div]

theorem translated_buffered {R:ℕ→ℝ}{V:ℕ→Set Site}{a b c:ℝ×ℝ}(Vok:BufferedRoom R V a b)
    (t:ℕ→Site)(lim:Tendsto (fun n=>axialAt (R n) (t n)) atTop (𝓝 c)):
    BufferedRoom R (fun n=>sitesTranslated (t n) (V n)) (c+a) (c+b):=by
  intro e ep
  have hp:0<e/2:=by linarith
  have h₁:=lim.fst_nhds
  have h₂:=lim.snd_nhds
  have l₁:c.1-e/2<c.1:=by linarith
  have l₂:c.2-e/2<c.2:=by linarith
  have u₁:c.1<c.1+e/2:=by linarith
  have u₂:c.2<c.2+e/2:=by linarith
  filter_upwards [Vok _ hp,h₁.eventually_const_lt l₁,h₁.eventually_lt_const u₁,
    h₂.eventually_const_lt l₂,h₂.eventually_lt_const u₂] with n v l r ll rr
  change _<(axialAt (R n) (t n)).1 at l
  change (axialAt (R n) (t n)).1<_ at r
  change _<(axialAt (R n) (t n)).2 at ll
  change (axialAt (R n) (t n)).2<_ at rr
  constructor
  · intro j hj
    rcases hj with ⟨⟨xl,xr⟩,yl,yr⟩
    refine ⟨j-t n,v.1 ?_,by abel⟩
    change axialAt (R n) (j-t n)∈rectPad a b (-(e/2))
    rw [axial_sub]
    change c.1+a.1-(-e)<_ at xl
    change _<c.1+b.1+(-e) at xr
    change c.2+a.2-(-e)<_ at yl
    change _<c.2+b.2+(-e) at yr
    exact ⟨⟨by dsimp;linarith only [xl,r],by dsimp;linarith only [xr,l]⟩,
      by dsimp;linarith only [yl,rr],by dsimp;linarith only [yr,ll]⟩
  rintro j ⟨i,iv,rfl⟩
  obtain ⟨⟨xl,xr⟩,yl,yr⟩:=v.2 iv
  change axialAt (R n) (t n+i)∈rectPad _ _ _
  rw [axial_add]
  exact ⟨⟨by dsimp at *;linarith only [xl,l],by dsimp at *;linarith only [xr,r]⟩,
    by dsimp at *;linarith only [yl,ll],by dsimp at *;linarith only [yr,rr]⟩

#print axioms nested_buffered
#print axioms translated_buffered
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
