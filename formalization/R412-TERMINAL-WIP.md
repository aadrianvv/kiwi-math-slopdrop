# R412 terminal integration checkpoint (23 Dec)

**Unverified working sources, not a proof certificate.** The six staged source files capture the proposed exact terminal cost assembly so it can be resumed after a machine reset. They may not compile yet. The already checked modules are on `dot-lean-r412-terminal`; the current main rank remains incomplete.

Remaining: strict verification of the page-cost equality, actual dynamic cap specialization, case-wise polynomial growth, and `all_terminal_send_fees`. Then combine with the independently checked original semantic terminal receipt and whole graph algorithm. No badge, new axiom, or main change is authorized by this checkpoint.

- `formalization/KiwiLean/R412/SearchTerminalPageCertificate.lean` (611da50492aee22124e3a78c86fb75c9d28fc8aa)
- `formalization/KiwiLean/R412/SearchTerminalDynamicBudget.lean` (58bb7bca9db3ce840517f5f7f499a7dd63fac9fe)
- `formalization/KiwiLean/R412/SearchTerminalReachedCaps.lean` (834c4de2740693a45487e71f45cc5190cec06c66)
- `formalization/KiwiLean/R412/SearchTerminalCaseBill.lean` (4220eb337cb82b782258437969d6d4dcd718af48)
- `formalization/KiwiLean/R412/SearchTerminalReachedBill.lean` (5d499ac73d83c607acbbbb3ae28cd33cabca9863)
- `formalization/KiwiLean/R412/SearchTerminalAllSendFees.lean` (364ee91e1871326d2f410eb2762ee69e4448e0cf)
