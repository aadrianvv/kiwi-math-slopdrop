import KiwiLean.R404.Dec26FilteredContourCompletion
import KiwiLean.R404.Dec26OrdinaryVoteObstructs
/-! Genuine physical finite signed atlas, reverse direction: whenever its
all-positive detector fires, it rules out the original soft wired blue connection
on the same field. Only non-wired seams need a regular arm charge. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem physical_atlas_sound {ρ:Type*}
    (D P Q:Rect)(cent:ρ→Site)(N d r h k:ℕ)(ω:Config)(x y:Site)
    (hx:x∈core D P k)(hy:y∈core D Q k)(sc:r≤h+1)(gap:r+(h+1)+1<d)
    (wide:2*((h+1:ℕ):ℤ)≤D.xhi-D.xlo)(tall:2*((h+1:ℕ):ℤ)≤D.yhi-D.ylo)
    (rx:∀s,x∉(Rect.box (cent s) (2*d)).sites)(ry:∀s,y∉(Rect.box (cent s) (2*d)).sites)
    (gx:∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) (h+1)).sites)
    (gy:∀i:Port ρ N,y∉(Rect.box (vertexCenter cent d r i) (h+1)).sites)
    (regular:∀i:Port ρ N,boxAround (vertexCenter cent d r i) (h+2)⊆D.sites →
      ¬regularObstruction ω (vertexCenter cent d r i) r h):
    (wallAtlas D cent N d r h).ordinaryVote D P Q (k+(r+(h+1))) ω x y →
      ¬wireRead D P Q k false ω:=by
  let A:=wallAtlas D cent N d r h
  have slim (i:Port ρ N): A.patch i⊆bank cent d r i:=fun _ z=>z.1
  apply A.no_wire_of_ordinary_vote D P Q k r h ω x y hx hy sc (vertexCenter cent d r)
    (fun _=>rfl) (fun _ _ z=>z.1.2.2) rx ry gx gy
  · rintro ⟨s,i,j⟩ mask ni nj
    rcases mask with ⟨a,b⟩|⟨a,b⟩
    · have h0:i.2.1=j.1:=a.trans b.symm
      have sep:=long_leg_both_ends cent gap h0 (ni.mono (slim i)) (nj.mono (slim j))
      exact ⟨sep.2.mono_left (slim i),sep.1.mono_left (slim j)⟩
    have h0:j.2.1=i.1:=a.trans b.symm
    have sep:=long_leg_both_ends cent gap h0 (nj.mono (slim j)) (ni.mono (slim i))
    exact ⟨sep.1.mono_left (slim i),sep.2.mono_left (slim j)⟩
  intro i
  by_cases cap:boxAround (vertexCenter cent d r i) (h+2)⊆D.sites
  · exact Or.inl ⟨cap,regular i cap⟩
  refine Or.inr ⟨?_,?_⟩
  · intro z hz
    have lean:z∈keepSide D (vertexCenter cent d r i) (h+2):=hz.2
    simpa only [keepSide,ite_eq_right cap] using lean
  change _ - _ ≤ D.xhi-D.xlo ∧ _ - _ ≤ D.yhi-D.ylo
  change (vertexCenter cent d r i).1+(h+1:ℕ)-((vertexCenter cent d r i).1-(h+1:ℕ))≤_ ∧
    (vertexCenter cent d r i).2+(h+1:ℕ)-((vertexCenter cent d r i).2-(h+1:ℕ))≤_
  omega

#print axioms physical_atlas_sound
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
