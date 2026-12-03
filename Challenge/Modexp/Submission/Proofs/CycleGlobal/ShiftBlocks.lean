import Challenge.Modexp.Submission.Proofs.Prepared.StackArgs
import Challenge.Modexp.Submission.Proofs.CycleGlobal.Binding
import Challenge.Modexp.Submission.Proofs.CycleGlobal.ShiftPaths
open CycleSubmission.SharedStackArgs
noncomputable section
set_option warningAsError false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
/-! Loop-body blocks of the shift-reduce routine split before their exit tests, so
that each block reduction stays small enough for the kernel. -/
namespace CycleSubmission.Global.Fast
open Challenge.Modexp
open Challenge.Modexp.Submission.Proofs
open Challenge.Modexp.Submission.Proofs.Bytecode
open Challenge.Modexp.Submission.Proofs.Fast
open EvmSemantics
open EvmSemantics.EVM
open Challenge.Modexp.Submission.Proofs.Bytecode
/-- The add-round body up to its store (`blk3157` instructions 0..22). -/
def blk3157a :
    List (Challenge.EvmProof.Stepper.Located CycleSubmission.Artifact.artifact .Osaka) :=
  [opAt 2492 .JUMPDEST,
   opAt 2493 (.Dup ⟨0,by decide⟩),
   opAt 2494 .MLOAD,
   pushAt 2495 2 2112,
   opAt 2496 (.Dup ⟨2,by decide⟩),
   opAt 2497 .SUB,
   opAt 2498 .MLOAD,
   opAt 2499 (.Dup ⟨1,by decide⟩),
   opAt 2500 .ADD,
   opAt 2501 (.Swap ⟨0,by decide⟩),
   opAt 2502 (.Dup ⟨1,by decide⟩),
   opAt 2503 .LT,
   opAt 2504 (.Swap ⟨0,by decide⟩),
   opAt 2505 (.Dup ⟨3,by decide⟩),
   opAt 2506 .ADD,
   opAt 2507 (.Swap ⟨2,by decide⟩),
   opAt 2508 (.Dup ⟨3,by decide⟩),
   opAt 2509 .LT,
   opAt 2510 .OR,
   opAt 2511 (.Swap ⟨1,by decide⟩),
   opAt 2512 (.Dup ⟨1,by decide⟩),
   opAt 2513 .MSTORE]
/-- The exit test of the add-round body (`blk3157` instructions 23..30). -/
def blk3157b :
    List (Challenge.EvmProof.Stepper.Located CycleSubmission.Artifact.artifact .Osaka) :=
  [pushAt 2514 1 31,
   opAt 2515 .NOT,
   opAt 2516 .ADD,
   pushAt 2517 2 2111,
   opAt 2518 (.Dup ⟨1,by decide⟩),
   opAt 2519 .GT,
   pushAt 2520 2 3234,
   opAt 2521 .JUMPI]
/-- The five padding `JUMPDEST`s on the add-round fall-through (indices 2401 to 2405). -/
def blk3157c :
    List (Challenge.EvmProof.Stepper.Located CycleSubmission.Artifact.artifact .Osaka) :=
  []
end CycleSubmission.Global.Fast
