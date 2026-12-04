import Challenge.Modexp.Submission.Proofs.Prepared.StackArgs
import Challenge.Modexp.Submission.Proofs.Prepared.Arithmetic
import Challenge.Modexp.Submission.Proofs.Cycle.DoubleInput
import Challenge.Modexp.Submission.Proofs.Fast.Monpro
import Challenge.Modexp.Submission.Proofs.Bytecode.WindowNibbleDefs
namespace R9InvConsumeExec
theorem subAddSwap (a b p : EvmSemantics.UInt256) : (p - b) + a = p + (a - b) := by
  apply Challenge.EvmProof.Word.word_ext
  rw [Challenge.EvmProof.Word.word_toNat_add, Challenge.EvmProof.Word.word_toNat_add, Challenge.EvmProof.Word.word_toNat_sub, Challenge.EvmProof.Word.word_toNat_sub]
  have ha : a.toNat < 2^256 := a.val.isLt
  have hb : b.toNat < 2^256 := b.val.isLt
  have hp : p.toNat < 2^256 := p.val.isLt
  omega
end R9InvConsumeExec
