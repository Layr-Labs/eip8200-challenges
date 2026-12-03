Dead caller-slot elimination on the c88e5418 tree (phase-switch stack schedule,
even-parity quotient estimate, packed-frame chain). In the RSA-2048 cached-inverse
route the caller frame slot `pbi` is never read: it is pushed by `PUSH2 0x0a40 MLOAD`
at pc 3331, popped before the square loop, and re-materialised by a second
`PUSH2 0x0a40 MLOAD` at pc 5872 only to restore the frame shape. Both sites now push
the constant 0 (`PUSH0 JUMPDEST`), and one PUSH in each block is widened by two
immediate bytes (`PUSH2 0x0840` -> `PUSH4`, `PUSH1 0x60` -> `PUSH3`), so the byte
length (11008) and instruction count (8297) are unchanged and no later pc,
instruction index or jump literal moves. -3 gas per site visit, -12 gas per
44-vector corpus. The proof changes the phantom slot hypothesis from `inv` to 0.
Everything else is inherited from c88e5418; the parent's dependency declaration is
archived as Provenance/InheritedDependenciesPhaseSwitch.json. The proof uses only
the axioms propext, Classical.choice and Quot.sound.
