import Challenge.Modexp.Submission.Proofs.Prepared.StackArgs
import Challenge.Modexp.Submission.Proofs.CycleGlobal.Binding
import Challenge.Modexp.Submission.Proofs.CycleGlobal.FastDefs
open CycleSubmission.SharedStackArgs
noncomputable section
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
/-! Basic-block instruction paths, group 0 (instructions 977..1027). -/
namespace CycleSubmission.Global.Fast
open Challenge.Modexp
open Challenge.Modexp.Submission.Proofs
open Challenge.Modexp.Submission.Proofs.Bytecode
open Challenge.Modexp.Submission.Proofs.Fast
open EvmSemantics
open EvmSemantics.EVM
open Challenge.Modexp.Submission.Proofs.Bytecode
/-- Instructions 977..985, pc 1314..1326. -/
def blk977 :
    List (Challenge.EvmProof.Stepper.Located CycleSubmission.Artifact.artifact .Osaka) :=
  [opAt 388 .JUMPDEST,
   pushAt 389 1 64,
   opAt 390 .CALLDATALOAD,
   pushAt 391 1 33,
   opAt 392 (.Dup ⟨1,by decide⟩),
   opAt 393 .SUB,
   pushAt 394 1 223,
   opAt 395 .LT,
   pushAt 396 2 10322,
   opAt 397 .JUMPI]
/-- Instructions 986..989, pc 1133..1137.  The EIP-7834 oversize test that used to
follow the two header loads (13 instructions, `DUP3 PUSH2 1024 LT DUP3 PUSH2 1024 LT OR
DUP2 PUSH2 1024 LT OR PUSH2 <BAIL3> JUMPI`) is gone from the bytecode: `ValidInput`
bounds every declared size by 1024, so its `JUMPI` was never taken.  The block now falls
straight through to the top-limb block at instruction 872, pc 1138. -/
def blk986 :
    List (Challenge.EvmProof.Stepper.Located CycleSubmission.Artifact.artifact .Osaka) :=
  [pushAt 398 1 32,
   opAt 399 .CALLDATALOAD,
   pushAt 400 0 0,
   opAt 401 .CALLDATALOAD]
/-- Instructions 417..455, pc 598..648: the top-limb, parity, width and Montgomery-inverse
checks, ORed into one `JUMPI` (the bail target is a `PUSH2` at 645 that absorbed the former
padding `JUMPDEST`). -/
def blk1003 :
    List (Challenge.EvmProof.Stepper.Located CycleSubmission.Artifact.artifact .Osaka) :=
  [pushAt 402 1 31,
   opAt 403 (.Dup ⟨3,by decide⟩),
   opAt 404 .ADD,
   pushAt 405 1 5,
   opAt 406 .SHR,
   opAt 407 (.Dup ⟨0,by decide⟩),
   pushAt 408 1 5,
   opAt 409 .SHL,
   pushAt 410 1 96,
   opAt 411 (.Dup ⟨3,by decide⟩),
   opAt 412 .ADD,
   opAt 413 (.Dup ⟨4,by decide⟩),
   opAt 414 .ADD,
   opAt 415 (.Dup ⟨0,by decide⟩),
   opAt 416 .CALLDATALOAD,
   pushAt 417 0 0,
   opAt 418 .SGT,
   opAt 419 .ISZERO,
   pushAt 420 1 32,
   opAt 421 (.Dup ⟨7,by decide⟩),
   opAt 422 (.Dup ⟨3,by decide⟩),
   opAt 423 .ADD,
   opAt 424 .SUB,
   opAt 425 .CALLDATALOAD,
   opAt 426 .NOT,
   opAt 427 (.Dup ⟨0,by decide⟩),
   pushAt 428 0 0,
   opAt 429 .SUB,
   opAt 430 .AND,
   pushAt 431 1 2,
   opAt 432 .GT,
   opAt 433 (.Dup ⟨7,by decide⟩),
   pushAt 434 1 127,
   opAt 435 .AND,
   opAt 436 .OR,
   opAt 437 .OR,
   pushAt 438 1 174,
   opAt 439 .JUMPI]
end CycleSubmission.Global.Fast
