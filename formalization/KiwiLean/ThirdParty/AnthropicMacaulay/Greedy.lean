/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

Adapted from the following pinned sources:
https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_Nat_MacaulayPow.lean
Changes for Kiwi: Moved this definition into the dedicated namespace and narrowed its imports. The recursion is unchanged.
See the LICENSE, NOTICE, and SOURCE.md files in this directory.
-/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find

set_option autoImplicit false

namespace KiwiLean.ThirdParty.AnthropicMacaulay

def macaulayPow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, a =>
      (Nat.findGreatest (fun k => k.choose (d + 1) ≤ a) (a + d + 1) + 1).choose (d + 2) +
        macaulayPow d (a - (Nat.findGreatest (fun k => k.choose (d + 1) ≤ a) (a + d + 1)).choose (d + 1))

end KiwiLean.ThirdParty.AnthropicMacaulay
