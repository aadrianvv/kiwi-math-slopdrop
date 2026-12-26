#!/usr/bin/env python3
"""An independent kernel-only numerical replay with an exact final canonical bridge.
Local recurrence bodies are generated from the pinned public sources. No opaque
axioms, native_decide, external checked-oracle assumptions or compiled plugins."""
from gen26 import *
def span(f,start,stop):return (root/(f+'.lean')).read_text().split(start,1)[1].split(stop,1)[0].join((start,'')).strip()
base='namespace KiwiLean.S0047.FiniteAtlas26.NativeChars\n'
def makeportable():
 s='import KiwiLean.S0047.FiniteMemoReplay\nimport Mathlib.Data.Nat.Pairing\nimport Mathlib.GroupTheory.Perm.Centralizer\n\n/-! Standalone numerical side of the finite atlas. The final bridge equates the literal evaluator with the canonical Specht character evaluator. -/\n'+base+'open Finset\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'
 b=[span('FiniteTenTable','def tenPartCode','example :'),span('RimRows','def readRow','\n\n'),span('SparseRims','def stripRowsAt','def potentialRims'),span('FiniteFastCharacter','def listHook','private theorem listProd_range'),span('FiniteFastCharacter','def listRim','private theorem listSum_range'),span('FiniteFastCharacter','def directEndpoint','theorem directEndpoint_correct'),span('IndexedMNCache','structure MNEntry','def indexedMN'),span('IndexedMNCache','def indexedMN','private theorem lookup_is_cited'),span('IndexedMNCache','private theorem lookup_is_cited','/-- Only the explicitly listed nodes')]
 b[5]=b[5].replace('def directEndpoint','def directEndpoint',1)
 b[7]=b[7].replace(': MNCache',': (List ℕ → List ℕ → Option ℤ)')
 s+='abbrev RowEvaluator := List ℕ → List ℕ → ℤ\nabbrev MNCache := List ℕ → List ℕ → Option ℤ\n\n'+'\n\n'.join(b)
 core=(out/'FiniteEndpointOracle.lean').read_text().split('namespace EndpointOracle\n',1)[1].split('end EndpointOracle',1)[0].replace('  rw [directEndpoint.eq_def u c]\n  rfl','  rw [directEndpoint.eq_def u c] <;> rfl')
 s+='\n\nnamespace EndpointOracle\n'+core+'end EndpointOracle\nend KiwiLean.S0047.FiniteAtlas26.NativeChars\n'
 (out/'FiniteOracle26NativeChars.lean').write_text(s)
 from gen26 import make
 make()
 for p in list(out.glob('FiniteOracle26Rows*.lean'))+list(out.glob('FiniteOracle26Checked*.lean'))+[out/'FiniteOracle26Tables.lean',out/'FiniteOracle26Correct.lean']:
  s=p.read_text().replace('import KiwiLean.S0047.FiniteEndpointOracle','import KiwiLean.S0047.FiniteOracle26NativeChars').replace('KiwiLean.S0047.FiniteAtlas26.Cert','KiwiLean.S0047.FiniteAtlas26.NativeChars').replace('open OAI.Saxl\n','')
  if p.name=='FiniteOracle26Correct.lean':
   s='import Mathlib.Tactic.IntervalCases\n'+s
   p=out/'FiniteOracle26NativeCorrect.lean'
  p.write_text(s)
 # Keep consumers of the original fitted_eq name canonical:
 (out/'FiniteOracle26Correct.lean').write_text('''import KiwiLean.S0047.FiniteOracle26NativeCorrect
import KiwiLean.S0047.FiniteFastCharacter

namespace KiwiLean.S0047.FiniteAtlas26.Cert
abbrev fitted := NativeChars.fitted

/-- The standalone replay uses exactly the true endpoint recursion, not a surrogate
integer table: compare the underlying recurrence, including the small character table
and the hook dimension terminal, before certifying signed multiplicities. -/
theorem fitted_eq : fitted = directEndpoint := by
  apply NativeChars.fitted_eq.trans
  funext u c
  induction c generalizing u with
  | nil => rfl
  | cons k c ih =>
    rw [NativeChars.directEndpoint.eq_def u (k :: c), directEndpoint.eq_def u (k :: c)]
    by_cases small : (k :: c).sum ≤ 10
    · simp only [small,ite_true]
      rfl
    by_cases ident : k :: c = List.replicate (k :: c).sum 1
    · simp only [small,ident,ite_false,ite_true]
      rfl
    simp only [small,ident,ite_false,ih]
    rfl

#print axioms fitted_eq
end KiwiLean.S0047.FiniteAtlas26.Cert
''')
if __name__=='__main__':makeportable()
