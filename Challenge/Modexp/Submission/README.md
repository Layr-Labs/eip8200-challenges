Padding-JUMPDEST removal on the dead-pbi tree (469b38fe, itself on c88e5418:
phase-switch stack schedule, even-parity quotient estimate, packed-frame chain).
Eight JUMPDESTs (six sites) that are executed but never jumped to were fillers
left by earlier byte-neutral edits: pc 81 (Fermat generic load), 3334 and 5875
(dead-pbi sites), 8730 (R5 cached prologue), 9829-9831 (R5 product column 4) and
10434 (RSA phase switch). Each is deleted and an adjacent PUSH in the same block
is widened by one zero byte, so the byte length (11008) and every PC outside the
edited windows are unchanged; the instruction count drops from 8297 to 8289 and
all later instruction indices in the proofs (block bindings, PC lemmas, range
lemmas, jump-destination and decode facts, Artifact chunking, PC certificate)
are shifted by script and re-checked against the decoded image. -15 gas per
44-vector corpus versus 469b38fe on every tested seed (-27 versus c88e5418).
Everything else is inherited; c88e5418's dependency declaration stays archived
as Provenance/InheritedDependenciesPhaseSwitch.json. The proof uses only the
axioms propext, Classical.choice and Quot.sound.
