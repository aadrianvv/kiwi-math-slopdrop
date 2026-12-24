# R412 terminal integration recovery checkpoint (23 Dec)

**Unverified working sources, not a finished proof.** Six staged source files capture revised actual terminal cost assembly for reset recovery, including a Type-0 case representation using the machine's uniquely retrieved placement. Some may already have independent strict receipts as checking progresses; this working branch is not the verified certificate branch. The independently checked terminal certificate is on `dot-lean-r412-terminal`.

Remaining: strict verification of actual dynamic cap specialization, uniform case growth and `all_terminal_send_fees`, then unconditional original graph-level theorem with independently checked terminal semantics. No new badge or main change.

- `formalization/KiwiLean/R412/SearchTerminalDynamicBudget.lean` (58bb7bca9db3ce840517f5f7f499a7dd63fac9fe)
- `formalization/KiwiLean/R412/SearchTerminalReachedCaps.lean` (6bd362e9eaf30cf0d8a1daca3251c462b6f6179e)
- `formalization/KiwiLean/R412/SearchTerminalCaseBase.lean` (35f9ee6a5afcbdd504472a4ac93ec4599a6a8371)
- `formalization/KiwiLean/R412/SearchTerminalCaseBill.lean` (0b771b0f147205084585445bcc087dc2bafe1444)
- `formalization/KiwiLean/R412/SearchTerminalReachedBill.lean` (61bc2e35ee012c4e3c0d84f3a3a9e32bb5300a87)
- `formalization/KiwiLean/R412/SearchTerminalAllSendFees.lean` (c7cff4bbb7acbf92f729c0a0eb63dfcc739bde81)
