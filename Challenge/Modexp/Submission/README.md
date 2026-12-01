Phase-switch stack schedule on the 9780db5e tree (even-parity quotient estimate,
packed-frame chain). The six stack instructions after the MCOPY in the RSA
phase-switch block (pcs 10426-10434) become PUSH2 2515, SWAP13, DUP15, PUSH1 7,
SHR, JUMPDEST: the same final stack, one SWAP1 fewer, and a JUMPDEST filler that
keeps the byte length (11008) and instruction count (8297) so no later pc,
instruction index or jump literal moves. -2 gas per visit, -4 gas per 44-vector
corpus. Everything else is inherited from 9780db5e; the parent's dependency
declaration is archived as Provenance/InheritedDependenciesEvenHead.json. The
proof uses only the axioms propext, Classical.choice and Quot.sound.
