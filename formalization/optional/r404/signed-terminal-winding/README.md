# Signed differential winding at two arbitrary sites

This **optional** patch only appends a corollary; it is not applied on the branch or in its primary build. It exposes the signed winding certificate used internally by the triangular discrete Jordan proof. This avoids unnecessarily invalidating unrelated cached importers of the public shortcut theorem. No new axiom or external source is used.

From `formalization/`, verify that the SHA-256 of `KiwiLean/R404/TriangularShortcutSeparator.lean` is `921e68c07726e7069a09d6619f9e0704602cc53abe7f5395f3ac70009749562c`, then run `patch -p1 < optional/r404/signed-terminal-winding/append.patch` from `formalization/`. Verify the patched SHA-256: `bbaadf7f7cdf69adceda9f4553611fedc2465edd23d51c0f2beb88af90a0d514`. No other source changes.

**Exact statement.** For any finite set of allowed sites U containing x,y, if a set B contains all neighbors of all sites of U, nonconnection in U is equivalent to the existence of a closed walk all of whose vertices belong to B minus U and whose integer winding numbers about x and y differ. The return implication uses simple-loop extraction and planar separation. No parity convention, distinctness assumption on x,y, or large-scale arm estimate is needed. The old public proof and theorem are byte-for-byte unchanged.

**Kernel replay:** 137-source dependency cone, warnings as errors, no sorry, both original and appended declarations checked. Both depend only on `propext`, `Classical.choice`, and `Quot.sound`. The unpatched source has one direct in-repo importer, `TriangularShortcutClosedArms`; this optional append is not added as a normal build dependency.
