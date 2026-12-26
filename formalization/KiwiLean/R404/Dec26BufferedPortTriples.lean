import KiwiLean.R404.Dec26BufferedIntegerRooms
import KiwiLean.R404.Dec25CorridorTerminalGauge

/-! A buffered approximation also permits boundary/zero-width original
terminals: at the *positive* width selected for a read only its four
soft endpoints enter. The nested-domain and both bank comparisons are
all samplewise monotonicities in the same site configuration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology

theorem open_buffered (R:ℕ→ℝ)(A B:ℕ→ℝ×ℝ)(a b:ℝ×ℝ)
    (la:Tendsto A atTop (𝓝 a))(lb:Tendsto B atTop (𝓝 b)):
    BufferedRoom R (fun n=>axialAt (R n) ⁻¹' (Ioo (A n).1 (B n).1 ×ˢ Ioo (A n).2 (B n).2)) a b:=by
  intro e ep
  have x:=la.fst_nhds
  have y:=la.snd_nhds
  have r:=lb.fst_nhds
  have t:=lb.snd_nhds
  have near (w:ℝ):w-e<w ∧ w<w+e:=⟨by linarith,by linarith⟩
  filter_upwards [x.eventually_const_lt (near _).1,x.eventually_lt_const (near _).2,
    y.eventually_const_lt (near _).1,y.eventually_lt_const (near _).2,
    r.eventually_const_lt (near _).1,r.eventually_lt_const (near _).2,
    t.eventually_const_lt (near _).1,t.eventually_lt_const (near _).2] with n xl xh yl yh rl rh tl th
  constructor
  · rintro i ⟨⟨i₁,i₂⟩,i₃,i₄⟩
    exact ⟨⟨by linarith only [i₁,xh],by linarith only [i₂,rl]⟩,
      by linarith only [i₃,yh],by linarith only [i₄,tl]⟩
  rintro i ⟨⟨i₁,i₂⟩,i₃,i₄⟩
  exact ⟨⟨xl.trans i₁,i₂.trans rh⟩,yl.trans i₃,i₄.trans th⟩

def strictBox (l h L H:ℝ×ℝ):Prop:=L.1<l.1 ∧ h.1<H.1 ∧ L.2<l.2 ∧ h.2<H.2

theorem buffered_triple {R:ℕ→ℝ}(V W:Fin 3→ℕ→Set Site)(a b c d:Fin 3→ℝ×ℝ)
    (hv:∀i,BufferedRoom R (V i) (a i) (b i))(hw:∀i,BufferedRoom R (W i) (c i) (d i))
    (inside:∀i,strictBox (a i) (b i) (c i) (d i))(col:Bool):
    ∀ᶠ n in atTop,colourCross (V 0 n) (V 1 n) (V 2 n) col⊆colourCross (W 0 n) (W 1 n) (W 2 n) col:=by
  have h (i:Fin 3):∀ᶠ n in atTop,V i n⊆W i n:=nested_buffered (hv i) (hw i) (inside i).1
    (inside i).2.1 (inside i).2.2.1 (inside i).2.2.2
  filter_upwards [h 0,h 1,h 2] with n domain left right
  rintro f ⟨i,ih,j,jh,walk⟩
  exact ⟨i,left ih,j,right jh,walk.mono (inter_subset_inter domain Subset.rfl)⟩

#print axioms open_buffered
#print axioms buffered_triple
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
