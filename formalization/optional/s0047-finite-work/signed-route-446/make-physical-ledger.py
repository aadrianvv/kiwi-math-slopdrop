"""Bind the 42 fixed degree-27 certificate bands to their consumed original rows."""
from pathlib import Path
import re,ast,functools,collections,argparse
args=argparse.ArgumentParser();args.add_argument('--worktree',required=True,type=Path);w=args.parse_args().worktree;r=w/'KiwiLean/S0047'
full=''.join((r/f'Middle27SlimBlock{i}.lean').read_text() for i in [2,6])
bs=re.findall(r'(?m)^theorem band_ok(\d+) : checked (\d+) (\d+) band\1 = true',full)
assert len(bs)==42
# Separately check their actual sorted Young rows before generating any Lean source.
@functools.lru_cache(None)
def parts(n,k):
 if n==0:return [()]
 return [(i,)+u for i in range(1,min(n,k)+1) for u in parts(n-i,i)]
rows=[];tagCt=collections.Counter()
for n,xx,yy in bs:
 x,y=int(xx),int(yy);cand=[(x,y)+l for l in parts(27-x-y,y) if len(l)>=5]
 hints=ast.literal_eval(re.search(rf'(?ms)^def band{n} : List Hint := (\[.*?\])\s*\ntheorem band_',full)[1])
 assert len(cand)==len(hints);rows+=cand;tagCt.update(t[0] for t in hints)
assert len(rows)==len(set(rows))==1398 and tagCt=={0:912,1:446,2:39,3:1}
prefix='namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven\nopen Seven\nset_option maxHeartbeats 1500000\nset_option maxRecDepth 35000\n'
end='\nend KiwiLean.S0047.FiniteCore.Slim27.TwentySeven\n'
code='''/-- A certificate for a recorded *pair*, not just some witness on the same row. -/
theorem scan_at_record {p : List ℕ → Hint → Bool} {ls : List (List ℕ)} {hs : List Hint}
    (ok : scan p ls hs = true) {l : List ℕ} {q : Hint} (mem : (l,q) ∈ ls.zip hs) :
    p l q = true := by
  induction ls generalizing hs with
  | nil => simp at mem
  | cons a xs ih =>
    cases hs with
    | nil => simp at mem
    | cons h hs =>
      rw [scan,Bool.and_eq_true] at ok
      change (l,q) ∈ (a,h)::xs.zip hs at mem
      rcases List.mem_cons.mp mem with E|M
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj E
        exact ok.1
      · exact ih ok.2 M

theorem recorded_rank_gate {x y : ℕ} {hs : List Hint} {l : List ℕ} {q : Hint}
    (check : checked x y hs = true) (mem : (l,q) ∈ (suffixes 27 x y).zip hs)
    (tag : q.1 = 0) : rank3 x y l = true := by
  have H := scan_at_record (p:=pass x y) check mem
  simpa [pass,tag] using H

theorem zip_right_exact {α β : Type} (ls : List α) (hs : List β) (len : ls.length = hs.length) :
    (ls.zip hs).map Prod.snd = hs := by
  induction ls generalizing hs with
  | nil => cases hs <;> simp_all
  | cons l ls ih =>
    cases hs with
    | nil => simp at len
    | cons h hs =>
      change h :: ((ls.zip hs).map Prod.snd) = h::hs
      exact congrArg (List.cons h) (ih hs (by simpa using len))

#print axioms recorded_rank_gate
#print axioms zip_right_exact
'''
(r/'Middle27RecordMatch.lean').write_text('import KiwiLean.S0047.Middle27SlimPredicate\n'+prefix+code+end)
bdef='abbrev CertificateBand := ℕ × ℕ × List Hint\ndef widthKey (b : CertificateBand) := (b.1,b.2.1)\ndef rowTail (b : CertificateBand) := suffixes 27 b.1 b.2.1\ndef literalBands : List CertificateBand := ['+','.join(f'({x},{y},band{n})' for n,x,y in bs)+']\n'
common="theorem rowTail_nodup (b : CertificateBand) : (rowTail b).Nodup := by\n  unfold rowTail suffixes\n  rw [quickPartitionRows_eq]\n  exact (partitionRows_nodup _ _).filter _\n\ndef NoUnused (b : CertificateBand) : Prop := (rowTail b).length = b.2.2.length ∧ (rowTail b).Nodup\ninstance (b : CertificateBand) : Decidable (NoUnused b) := by unfold NoUnused; infer_instance\n"
(r/'Middle27AlignedData.lean').write_text('import KiwiLean.S0047.Middle27CertifiedInventory\nimport KiwiLean.S0047.Middle27RecordMatch\n'+prefix+bdef+common+end)
groups=[]
for j in range(0,len(bs),6):
 s='';module='Middle27AlignedRows'+str(j//6)
 for n,x,y in bs[j:j+6]:
  s+=f'theorem aligned{n} : NoUnused ({x},{y},band{n}) := ⟨by decide +kernel,rowTail_nodup _⟩\n'
 s+='#print axioms aligned'+bs[j][0]+'\n'
 (r/(module+'.lean')).write_text('import KiwiLean.S0047.Middle27AlignedData\n'+prefix+s+end);groups.append(module)
s='''/-- There are no trailing hints in any of the original 42 bands; the
fixed row prefixes are distinct, and within each band no tail is repeated. -/
theorem physical_band_inventory :
    (literalBands.map widthKey).Nodup ∧ literalBands.map (fun b => b.2.2) = auditedBands ∧
    ∀ b ∈ literalBands, NoUnused b := by
  refine ⟨by decide +kernel,rfl,?_⟩
  simp only [literalBands,List.forall_mem_cons]
  exact ⟨PROOFS,by simp⟩

theorem every_band_passes : ∀ b∈literalBands, checked b.1 b.2.1 b.2.2 = true := by
  simp only [literalBands,List.forall_mem_cons]
  exact ⟨CHECKS,by simp⟩

theorem every_band_is_wide : ∀ b∈literalBands, 2 ≤ b.1 := by decide +kernel

theorem every_hint_really_read (b : CertificateBand) (mem : b∈literalBands) :
    ((rowTail b).zip b.2.2).map Prod.snd = b.2.2 :=
  zip_right_exact _ _ (physical_band_inventory.2.2 b mem).1

#print axioms physical_band_inventory
#print axioms every_hint_really_read
'''.replace('PROOFS',','.join('aligned'+n for n,_,_ in bs)).replace('CHECKS',','.join('band_ok'+n for n,_,_ in bs))
(r/'Middle27ExactBandInventory.lean').write_text(''.join(f'import KiwiLean.S0047.{i}\n' for i in groups)+prefix+s+end)
print('Independent original shape enumeration:',len(bs),'widths,',len(set(rows)),'distinct sorted partitions; every one of',len(rows),'hints consumed.')

actual="""
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
theorem left_of_record {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (mem : (x,y) ∈ xs.zip ys) : x∈xs := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    cases ys with
    | nil => simp at mem
    | cons b ys =>
      change (x,y) ∈ (a,b)::xs.zip ys at mem
      rcases List.mem_cons.mp mem with E|M
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj E
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih M)

/-- Every actual Young diagram addressed by a rank-tagged record in the full
    finite ledger has both original exchange sectors. Only its authentic
    size-27 tableau, exact row read and stored tag are premises. -/
theorem signed_at_actual_rank_record {μ : YoungDiagram} (t : Tableau 27 μ)
    (b : CertificateBand) (B : b∈literalBands) {l : List ℕ} {q : Hint}
    (rows : μ.rowLens = b.1::b.2.1::l) (read : (l,q) ∈ (rowTail b).zip b.2.2)
    (tag : q.1 = 0) : Both (finiteSource 17) μ := by
  have area : μ.card = 27 := by simpa using (Fintype.card_congr t).symm
  have tail : l ∈ suffixes 27 b.1 b.2.1 := left_of_record read
  have hl : 5 ≤ l.length := of_decide_eq_true (List.mem_filter.mp tail).2
  have len := congrArg List.length rows
  simp only [length_rowLens,List.length_cons] at len
  have w : μ.rowLen 0 = b.1 := by
    rw [←readRow_rowLens,rows]
    rfl
  exact true_rank_witness area (by omega) (w.symm ▸ every_band_is_wide b B) rows
    (recorded_rank_gate (every_band_passes b B) read tag)

#print axioms signed_at_actual_rank_record
"""
(r/'Middle27ActualPhysicalRank.lean').write_text('import KiwiLean.S0047.Middle27SlimRankOnly\nimport KiwiLean.S0047.Middle27ExactBandInventory\n'+prefix+actual+end)
