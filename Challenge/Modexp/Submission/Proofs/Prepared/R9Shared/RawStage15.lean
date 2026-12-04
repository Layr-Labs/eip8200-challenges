import Challenge.Modexp.Submission.Proofs.Prepared.R9Shared.RawPrelude
open CycleSubmission.SharedStackArgs
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace R9InvConsumeExec
open EvmSemantics EvmSemantics.EVM YulEvmCompiler
open Challenge.EvmProof.Word Challenge.EvmProof.Stepper
open CycleSubmission.Prepared.Arithmetic
open Challenge.Modexp.Submission.Proofs.Bytecode.WindowNibbleKernel
open Challenge.Modexp.Submission.Proofs.Fast
local notation "W" => UInt256
local notation "N" => UInt256.ofNat
def stage15Part0Program : List Instr := [.push 2 800,.op .MLOAD,.op (.Swap sA4),.op .POP,.op (.Dup dA15),.op (.Dup dA15),.op (.Dup dA0),.op .ADD]
def stage15Part0Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : W) (rest : List W) : State :=
  let v0 : W := MachineState.readWord (s.memory) 800
  let v1 : W := w14 + w14
  {s with pc := N 5676,memory := s.memory,stack := v1::w15::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest}
theorem stage15Part0_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part0Program {s with pc := N 5666,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some (stage15Part0Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  have ha800 : (800 : W).toNat = 800 := rfl
  have hf800 := Monpro.activeWords_fix s 800 32 (by decide) (by norm_num) hact
  simp [hz,hzn,stage15Part0Program,stage15Part0Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity,ha800,hf800]
def stage15Part1Program : List Instr := [.op (.Dup dA10),.op (.Dup dA1),.op (.Dup dA3),.op .MULMOD,.op (.Swap sA1),.op .MUL,.op (.Dup dA2),.op .ADD]
def stage15Part1Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W) : State :=
  let v0 : W := UInt256.mulMod w1 w0 w10
  let v1 : W := w1 * w0
  let v2 : W := w2 + v1
  {s with pc := N 5684,memory := s.memory,stack := v2::v0::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest}
theorem stage15Part1_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part1Program {s with pc := N 5676,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest} = some (stage15Part1Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  simp [hz,hzn,stage15Part1Program,stage15Part1Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity]
def stage15Part2Program : List Instr := [.op (.Dup dA11),.op (.Dup dA13),.op .MUL,.op .ADD,.op (.Dup dA9),.op (.Dup dA15),.op .MUL,.op .ADD]
def stage15Part2Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W) : State :=
  let v0 : W := w12 * w11
  let v1 : W := v0 + w0
  let v2 : W := w14 * w9
  let v3 : W := v2 + v1
  {s with pc := N 5692,memory := s.memory,stack := v3::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest}
theorem stage15Part2_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part2Program {s with pc := N 5684,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest} = some (stage15Part2Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  simp [hz,hzn,stage15Part2Program,stage15Part2Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity]
def stage15Part3Program : List Instr := [.op (.Swap sA1),.op .ADD,.op (.Dup dA9),.op (.Dup dA11),.op (.Dup dA13),.op .MULMOD,.op .ADD,.op (.Dup dA9)]
def stage15Part3Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W) : State :=
  let v0 : W := w2 + w1
  let v1 : W := UInt256.mulMod w12 w11 w10
  let v2 : W := v1 + v0
  {s with pc := N 5700,memory := s.memory,stack := w10::v2::w0::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest}
theorem stage15Part3_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part3Program {s with pc := N 5692,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest} = some (stage15Part3Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  simp [hz,hzn,stage15Part3Program,stage15Part3Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity]
def stage15Part4Program : List Instr := [.op (.Dup dA14),.op (.Dup dA10),.op .MULMOD,.op .ADD,.op (.Dup dA9),.op (.Swap sA1),.push 30 1766847064778384329583297500742918515827483896875618958121606201292619775,.op .AND]
def stage15Part4Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W) : State :=
  let v0 : W := UInt256.mulMod w9 w14 w0
  let v1 : W := v0 + w1
  let v2 : W := UInt256.land (N 1766847064778384329583297500742918515827483896875618958121606201292619775) w2
  {s with pc := N 5738,memory := s.memory,stack := v2::v1::w10::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest}
theorem stage15Part4_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part4Program {s with pc := N 5700,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest} = some (stage15Part4Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  simp [hz,hzn,stage15Part4Program,stage15Part4Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity]
def stage15Part5Program : List Instr := [.op (.Dup dA0),.push 1 128,.op .MSTORE]
def stage15Part5Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W) : State :=
  let v0 : ByteArray := MachineState.writeBytes (s.memory) (Data.Bytes.natToBytesPadded w0.toNat 32) 128
  {s with pc := N 5742,memory := v0,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest}
theorem stage15Part5_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part5Program {s with pc := N 5738,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest} = some (stage15Part5Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  have ha128 : (128 : W).toNat = 128 := rfl
  have hf128 := Monpro.activeWords_fix s 128 32 (by decide) (by norm_num) hact
  simp [hz,hzn,stage15Part5Program,stage15Part5Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity,ha128,hf128]
def stage15Part6Program : List Instr := [.op (.Dup dA2),.op .SUB,.op .ADD,.push 3 2048,.op .MULMOD]
def stage15Part6Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W) : State :=
  let v0 : W := w1 - w0
  let v1 : W := w2 + v0
  let v2 : W := UInt256.mulMod (N 2048) v1 w2
  {s with pc := N 5750,memory := s.memory,stack := v2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest}
theorem stage15Part6_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Part6Program {s with pc := N 5742,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::w16::w17::rest} = some (stage15Part6Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 rest) := by
  have hz : ({val := 0} : W) = N 0 := rfl
  have hzn : ({val := 0} : W).toNat = 0 := rfl
  have capacity (j : Nat) (hj : j ≤ 63) : rest.length+j < 1024 := by omega
  simp [hz,hzn,stage15Part6Program,stage15Part6Model,runInstructions,runInstr,List.exchange,succ_ofNat_mod,ofNat_add_mod,Nat.add_assoc,State.activeWordsAfterUInt256,literal_eq_ofNat,capacity,subAddSwap]
def stage15Program : List Instr := (stage15Part0Program++(stage15Part1Program++(stage15Part2Program++(stage15Part3Program++(stage15Part4Program++(stage15Part5Program++stage15Part6Program))))))
def stage15Model (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : W) (rest : List W) : State :=
  let v0 : W := MachineState.readWord (s.memory) 800
  let v1 : W := w14 + w14
  let v2 : W := UInt256.mulMod w15 v1 w8
  let v3 : W := w15 * v1
  let v4 : W := w0 + v3
  let v5 : W := w10 * w9
  let v6 : W := v5 + v4
  let v7 : W := w12 * w7
  let v8 : W := v7 + v6
  let v9 : W := w0 + v2
  let v10 : W := UInt256.mulMod w10 w9 w8
  let v11 : W := v10 + v9
  let v12 : W := UInt256.mulMod w7 w12 w8
  let v13 : W := v12 + v11
  let v14 : W := UInt256.land (N 1766847064778384329583297500742918515827483896875618958121606201292619775) v8
  let v15 : ByteArray := MachineState.writeBytes (s.memory) (Data.Bytes.natToBytesPadded v14.toNat 32) 128
  let v16 : W := v13 - v14
  let v17 : W := w8 + v16
  let v18 : W := UInt256.mulMod (N 2048) v17 w8
  {s with pc := N 5750,memory := v15,stack := v18::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest}
theorem stage15_run (s : State) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : W) (rest : List W)
    (hcap : rest.length ≤ 960) (hact : 87 ≤ s.activeWords.toNat) :
    runInstructions stage15Program {s with pc := N 5666,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some (stage15Model s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest) := by
  let v0 : W := MachineState.readWord (s.memory) 800
  let v1 : W := w14 + w14
  let v2 : W := UInt256.mulMod w15 v1 w8
  let v3 : W := w15 * v1
  let v4 : W := w0 + v3
  let v5 : W := w10 * w9
  let v6 : W := v5 + v4
  let v7 : W := w12 * w7
  let v8 : W := v7 + v6
  let v9 : W := w0 + v2
  let v10 : W := UInt256.mulMod w10 w9 w8
  let v11 : W := v10 + v9
  let v12 : W := UInt256.mulMod w7 w12 w8
  let v13 : W := v12 + v11
  let v14 : W := UInt256.land (N 1766847064778384329583297500742918515827483896875618958121606201292619775) v8
  let v15 : ByteArray := MachineState.writeBytes (s.memory) (Data.Bytes.natToBytesPadded v14.toNat 32) 128
  let v16 : W := v13 - v14
  let v17 : W := w8 + v16
  let v18 : W := UInt256.mulMod (N 2048) v17 w8
  have h0 : runInstructions stage15Part0Program {s with pc := N 5666,memory := s.memory,stack := w0::w1::w2::w3::w4::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5676,memory := s.memory,stack := v1::w15::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part0Model,v0,v1] using stage15Part0_run ({s with memory := s.memory}) w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  have h1 : runInstructions stage15Part1Program {s with pc := N 5676,memory := s.memory,stack := v1::w15::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5684,memory := s.memory,stack := v4::v2::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part1Model,v2,v3,v4] using stage15Part1_run ({s with memory := s.memory}) v1 w15 w0 w1 w2 w3 v0 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  have h2 : runInstructions stage15Part2Program {s with pc := N 5684,memory := s.memory,stack := v4::v2::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5692,memory := s.memory,stack := v8::v2::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part2Model,v5,v6,v7,v8] using stage15Part2_run ({s with memory := s.memory}) v4 v2 w0 w1 w2 w3 v0 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  have h3 : runInstructions stage15Part3Program {s with pc := N 5692,memory := s.memory,stack := v8::v2::w0::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5700,memory := s.memory,stack := w8::v11::v8::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part3Model,v9,v10,v11] using stage15Part3_run ({s with memory := s.memory}) v8 v2 w0 w1 w2 w3 v0 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  have h4 : runInstructions stage15Part4Program {s with pc := N 5700,memory := s.memory,stack := w8::v11::v8::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5738,memory := s.memory,stack := v14::v13::w8::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part4Model,v12,v13,v14] using stage15Part4_run ({s with memory := s.memory}) w8 v11 v8 w1 w2 w3 v0 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  have h5 : runInstructions stage15Part5Program {s with pc := N 5738,memory := s.memory,stack := v14::v13::w8::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5742,memory := v15,stack := v14::v13::w8::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part5Model,v15] using stage15Part5_run ({s with memory := s.memory}) v14 v13 w8 w1 w2 w3 v0 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  have h6 : runInstructions stage15Part6Program {s with pc := N 5742,memory := v15,stack := v14::v13::w8::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} = some {s with pc := N 5750,memory := v15,stack := v18::w1::w2::w3::v0::w5::w6::w7::w8::w9::w10::w11::w12::w13::w14::w15::rest} := by
    simpa only [stage15Part6Model,v16,v17,v18] using stage15Part6_run ({s with memory := v15}) v14 v13 w8 w1 w2 w3 v0 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 rest hcap hact
  exact (runInstructions_append_some _ _ _ _ _ h0 (runInstructions_append_some _ _ _ _ _ h1 (runInstructions_append_some _ _ _ _ _ h2 (runInstructions_append_some _ _ _ _ _ h3 (runInstructions_append_some _ _ _ _ _ h4 (runInstructions_append_some _ _ _ _ _ h5 h6))))))
#print axioms stage15_run
end R9InvConsumeExec
