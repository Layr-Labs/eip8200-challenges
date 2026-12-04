import Challenge.Modexp.Submission.Proofs.Prepared.StackArgs
import Challenge.Modexp.Submission.Proofs.CycleGlobal.Binding
import Challenge.Modexp.Submission.Proofs.CycleGlobal.FastDefs
open CycleSubmission.SharedStackArgs
noncomputable section
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace CycleSubmission.Global.Fast
private abbrev runtimeArtifact := CycleSubmission.Artifact.artifact
open Challenge.Modexp
open Challenge.Modexp.Submission.Proofs
open Challenge.Modexp.Submission.Proofs.Bytecode
open Challenge.Modexp.Submission.Proofs.Fast
open EvmSemantics
open EvmSemantics.EVM
open Challenge.Modexp.Submission.Proofs.Bytecode
def blk2862 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 462 (.Dup ⟨0,by decide⟩),
   opAt 463 (.Dup ⟨3,by decide⟩),
   opAt 464 .XOR,
   pushAt 465 1 174,
   opAt 466 .JUMPI]
def blk2874 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 467 (.Dup ⟨0,by decide⟩),
   pushAt 468 1 96,
   pushAt 469 2 2112,
   opAt 470 .CALLDATACOPY]
def blkNegW :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2001 (.Dup ⟨0,by decide⟩),
   pushAt 2002 1 128,
   opAt 2003 .EQ,
   pushAt 2004 2 2501,
   opAt 2005 .JUMPI]
def negS8 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2006 1 224,
   opAt 2007 .MLOAD,
   pushAt 2008 0 0,
   opAt 2009 .SUB,
   pushAt 2010 2 1504,
   opAt 2011 .MSTORE]
def negN8a :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2012 1 192,
   opAt 2013 .MLOAD,
   opAt 2014 .NOT,
   pushAt 2015 2 1472,
   opAt 2016 .MSTORE]
def negN8b :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2017 1 160,
   opAt 2018 .MLOAD,
   opAt 2019 .NOT,
   pushAt 2020 2 1440,
   opAt 2021 .MSTORE]
def negN8c :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2022 1 128,
   opAt 2023 .MLOAD,
   opAt 2024 .NOT,
   pushAt 2025 2 1408,
   opAt 2026 .MSTORE]
def negN8d :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2027 1 96,
   opAt 2028 .MLOAD,
   opAt 2029 .NOT,
   pushAt 2030 2 1376,
   opAt 2031 .MSTORE]
def negS4 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 1963 1 96,
   opAt 1964 .MLOAD,
   pushAt 1965 0 0,
   opAt 1966 .SUB,
   pushAt 1967 2 1376,
   opAt 1968 .MSTORE]
def negJ4 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 1962 .JUMPDEST]
def negJ4b :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 1969 2 2612,
   opAt 1970 .JUMP]
def negJT :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2032 .JUMPDEST]
def blkNeg8 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  negS8++negN8a++negN8b++negN8c++negN8d
def blkNeg4 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  negJ4++negS4++negJ4b
def blkNegT :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2032 .JUMPDEST,
   pushAt 2033 1 64,
   opAt 2034 .MLOAD,
   opAt 2035 .NOT,
   pushAt 2036 2 1344,
   opAt 2037 .MSTORE,
   pushAt 2038 1 32,
   opAt 2039 .MLOAD,
   opAt 2040 .NOT,
   pushAt 2041 2 1312,
   opAt 2042 .MSTORE,
   pushAt 2043 0 0,
   opAt 2044 .MLOAD,
   opAt 2045 (.Dup ⟨0,by decide⟩),
   opAt 2046 .NOT,
   pushAt 2047 2 1280,
   opAt 2048 .MSTORE]
def blk2919a :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2049 (.Dup ⟨0,by decide⟩),
   pushAt 2050 0 0,
   opAt 2051 .SUB,
   opAt 2052 (.Dup ⟨1,by decide⟩),
   opAt 2053 .AND]
def blk2919b :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2055 (.Dup ⟨0,by decide⟩),
   pushAt 2056 1 1,
   opAt 2057 .ADD,
   pushAt 2058 2 1600,
   opAt 2059 .MSTORE,
   pushAt 2060 1 255,
   opAt 2061 .SUB,
   opAt 2062 (.Dup ⟨0,by decide⟩),
   pushAt 2063 2 1536,
   opAt 2064 .MSTORE,
   opAt 2065 .SHR,
   opAt 2066 (.Dup ⟨0,by decide⟩),
   pushAt 2067 2 1568,
   opAt 2068 .MSTORE,
   opAt 2069 (.Dup ⟨0,by decide⟩),
   opAt 2070 (.Dup ⟨0,by decide⟩),
   pushAt 2071 0 0,
   opAt 2072 .SUB,
   opAt 2073 .MOD,
   pushAt 2074 2 1632,
   opAt 2075 .MSTORE]
def blkNbHead :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2076 2 2720,
   opAt 2077 .MLOAD,
   opAt 2078 .MLOAD,
   opAt 2079 (.Dup ⟨0,by decide⟩),
   opAt 2080 (.Dup ⟨2,by decide⟩),
   opAt 2081 .MUL]
def blkNbSub :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2082 (.Dup ⟨0,by decide⟩),
   pushAt 2083 1 3,
   opAt 2084 .MUL,
   pushAt 2085 1 2,
   opAt 2086 .XOR,
   opAt 2087 (.Dup ⟨0,by decide⟩),
   opAt 2088 (.Dup ⟨2,by decide⟩),
   opAt 2089 .MUL,
   pushAt 2090 1 2,
   opAt 2091 .SUB,
   opAt 2092 .MUL,
   opAt 2093 (.Dup ⟨0,by decide⟩),
   opAt 2094 (.Dup ⟨2,by decide⟩),
   opAt 2095 .MUL,
   pushAt 2096 1 2,
   opAt 2097 .SUB,
   opAt 2098 .MUL,
   opAt 2099 (.Dup ⟨0,by decide⟩),
   opAt 2100 (.Dup ⟨2,by decide⟩),
   opAt 2101 .MUL,
   pushAt 2102 1 2,
   opAt 2103 .SUB,
   opAt 2104 .MUL,
   opAt 2105 (.Dup ⟨0,by decide⟩),
   opAt 2106 (.Dup ⟨2,by decide⟩),
   opAt 2107 .MUL,
   pushAt 2108 1 2,
   opAt 2109 .SUB,
   opAt 2110 .MUL,
   opAt 2111 (.Dup ⟨0,by decide⟩),
   opAt 2112 (.Dup ⟨2,by decide⟩),
   opAt 2113 .MUL,
   pushAt 2114 1 2,
   opAt 2115 .SUB,
   opAt 2116 .MUL,
   opAt 2117 (.Dup ⟨0,by decide⟩),
   opAt 2118 (.Swap ⟨1,by decide⟩),
   opAt 2119 .MUL,
   pushAt 2120 1 2,
   opAt 2121 .SUB,
   opAt 2122 .MUL]
def blkNbTailHead : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2123 (.Dup ⟨0,by decide⟩),
   opAt 2124 (.Swap ⟨1,by decide⟩),
   opAt 2125 .MUL,
   pushAt 2126 2 1664,
   opAt 2127 .MSTORE,
   opAt 2128 .MUL,
   pushAt 2129 0 0,
   opAt 2130 .SUB,
   pushAt 2131 2 2624,
   opAt 2132 .MSTORE,
   pushAt 2133 2 2522,
   opAt 2134 (.Dup ⟨4,by decide⟩),
   pushAt 2135 1 1,
   opAt 2136 .XOR,
   pushAt 2137 2 2771,
   opAt 2138 .JUMPI]
def blkNbTailByte : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2139 2 2656,
   opAt 2140 .MLOAD,
   opAt 2141 .CALLDATALOAD,
   pushAt 2142 0 0,
   opAt 2143 .BYTE,
   pushAt 2144 1 3,
   opAt 2145 .EQ,
   pushAt 2146 2 7895,
   opAt 2147 .MUL,
   opAt 2148 .ADD]
def blkNbTailJoin : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2149 .JUMPDEST,
   pushAt 2150 1 32,
   opAt 2151 .MLOAD,
   pushAt 2152 1 128,
   opAt 2153 .SHR,
   pushAt 2154 2 1536,
   opAt 2155 .MLOAD,
   pushAt 2156 2 1568,
   opAt 2157 .MLOAD,
   pushAt 2158 2 1664,
   opAt 2159 .MLOAD,
   pushAt 2160 2 1632,
   opAt 2161 .MLOAD,
   pushAt 2162 2 1504,
   opAt 2163 .MLOAD,
   pushAt 2164 2 1472,
   opAt 2165 .MLOAD,
   pushAt 2166 2 1440,
   opAt 2167 .MLOAD,
   pushAt 2168 2 1408,
   opAt 2169 .MLOAD,
   pushAt 2170 2 1376,
   opAt 2171 .MLOAD,
   pushAt 2172 2 1344,
   opAt 2173 .MLOAD,
   pushAt 2174 2 1312,
   opAt 2175 .MLOAD,
   opAt 2176 (.Dup ⟨14,by decide⟩)]
def blkNbTail (esize : Nat) : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  blkNbTailHead++(if UInt256.ofNat esize = UInt256.ofNat 1 then blkNbTailByte else [])++blkNbTailJoin
theorem jumpDestNbJoin : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 2771 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2149 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)] at h
  exact h
def blkZero8 : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 7789 .JUMPDEST,
   opAt 7790 (.Dup ⟨15,by decide⟩),
   pushAt 7791 2 2112,
   pushAt 7792 2 2080,
   opAt 7793 .MCOPY,
   pushAt 7794 2 2080,
   opAt 7795 .MLOAD,
   opAt 7796 (.Dup ⟨14,by decide⟩),
   pushAt 7797 2 2112,
   opAt 7798 .MLOAD,
   opAt 7799 (.Dup ⟨14,by decide⟩),
   opAt 7800 (.Dup ⟨0,by decide⟩),
   opAt 7801 (.Dup ⟨14,by decide⟩),
   opAt 7802 (.Dup ⟨5,by decide⟩),
   opAt 7803 .MULMOD,
   opAt 7804 (.Dup ⟨2,by decide⟩),
   opAt 7805 .ADDMOD,
   opAt 7806 (.Dup ⟨0,by decide⟩),
   opAt 7807 (.Swap ⟨1,by decide⟩),
   opAt 7808 .SUB,
   opAt 7809 (.Dup ⟨14,by decide⟩),
   opAt 7810 .MUL,
   opAt 7811 (.Swap ⟨1,by decide⟩),
   opAt 7812 (.Dup ⟨2,by decide⟩),
   pushAt 7813 1 128,
   opAt 7814 .SHR,
   opAt 7815 .MUL,
   opAt 7816 .GT,
   opAt 7817 (.Swap ⟨0,by decide⟩),
   opAt 7818 .SUB,
   pushAt 7819 2 2920,
   opAt 7820 .JUMP]
def blkZero4 : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 7822 .JUMPDEST,
   opAt 7823 (.Dup ⟨15,by decide⟩),
   pushAt 7824 2 2112,
   pushAt 7825 2 2080,
   opAt 7826 .MCOPY,
   pushAt 7827 2 2080,
   opAt 7828 .MLOAD,
   opAt 7829 (.Dup ⟨14,by decide⟩),
   pushAt 7830 2 2112,
   opAt 7831 .MLOAD,
   opAt 7832 (.Dup ⟨14,by decide⟩),
   opAt 7833 (.Dup ⟨0,by decide⟩),
   opAt 7834 (.Dup ⟨14,by decide⟩),
   opAt 7835 (.Dup ⟨5,by decide⟩),
   opAt 7836 .MULMOD,
   opAt 7837 (.Dup ⟨2,by decide⟩),
   opAt 7838 .ADDMOD,
   opAt 7839 (.Dup ⟨0,by decide⟩),
   opAt 7840 (.Swap ⟨1,by decide⟩),
   opAt 7841 .SUB,
   opAt 7842 (.Dup ⟨14,by decide⟩),
   opAt 7843 .MUL,
   opAt 7844 (.Swap ⟨1,by decide⟩),
   opAt 7845 (.Dup ⟨2,by decide⟩),
   pushAt 7846 1 128,
   opAt 7847 .SHR,
   opAt 7848 .MUL,
   opAt 7849 .GT,
   opAt 7850 (.Swap ⟨0,by decide⟩),
   opAt 7851 .SUB,
   pushAt 7852 2 10772,
   opAt 7853 .JUMP]
def blkEstimateSuffix8 : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2250 .JUMPDEST,
   pushAt 2251 32 115792089237316195423570985008687907853269984665640564039457584007913129639935,
   opAt 2252 (.Swap ⟨1,by decide⟩),
   opAt 2253 (.Dup ⟨14,by decide⟩),
   opAt 2254 .GT,
   opAt 2255 (.Dup ⟨2,by decide⟩),
   opAt 2256 .ADD,
   opAt 2257 .OR]
def blkEstimateSuffix4 : List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 8106 .JUMPDEST,
   pushAt 8107 32 115792089237316195423570985008687907853269984665640564039457584007913129639935,
   opAt 8108 (.Swap ⟨1,by decide⟩),
   opAt 8109 (.Dup ⟨14,by decide⟩),
   opAt 8110 .GT,
   opAt 8111 (.Dup ⟨2,by decide⟩),
   opAt 8112 .ADD,
   opAt 8113 .OR]
def blk3013 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2209 .JUMPDEST]
def blk3018 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2210 (.Dup ⟨15,by decide⟩),
   pushAt 2211 2 2112,
   pushAt 2212 2 2080,
   opAt 2213 .MCOPY]
def blk3026 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2214 2 2080,
   opAt 2215 .MLOAD,
   opAt 2216 (.Dup ⟨0,by decide⟩),
   opAt 2217 (.Dup ⟨14,by decide⟩),
   opAt 2218 .SHR,
   opAt 2219 (.Swap ⟨0,by decide⟩),
   pushAt 2220 2 1600,
   opAt 2221 .MLOAD,
   opAt 2222 .SHL,
   pushAt 2223 2 2112,
   opAt 2224 .MLOAD,
   opAt 2225 (.Dup ⟨15,by decide⟩),
   opAt 2226 .SHR,
   opAt 2227 .ADD,
   opAt 2228 (.Dup ⟨15,by decide⟩),
   opAt 2229 (.Swap ⟨0,by decide⟩),
   opAt 2230 (.Dup ⟨14,by decide⟩),
   opAt 2231 (.Dup ⟨0,by decide⟩),
   opAt 2232 (.Dup ⟨14,by decide⟩),
   opAt 2233 (.Dup ⟨5,by decide⟩),
   opAt 2234 .MULMOD,
   opAt 2235 (.Dup ⟨2,by decide⟩),
   opAt 2236 .ADDMOD,
   opAt 2237 (.Dup ⟨0,by decide⟩),
   opAt 2238 (.Swap ⟨1,by decide⟩),
   opAt 2239 .SUB,
   opAt 2240 (.Dup ⟨14,by decide⟩),
   opAt 2241 .MUL,
   opAt 2242 (.Swap ⟨1,by decide⟩),
   opAt 2243 (.Dup ⟨2,by decide⟩),
   pushAt 2244 3 128,
   opAt 2245 .SHR,
   opAt 2246 .MUL,
   opAt 2247 .GT,
   opAt 2248 (.Swap ⟨0,by decide⟩),
   opAt 2249 .SUB,
   opAt 2250 .JUMPDEST,
   pushAt 2251 32 115792089237316195423570985008687907853269984665640564039457584007913129639935,
   opAt 2252 (.Swap ⟨1,by decide⟩),
   opAt 2253 (.Dup ⟨14,by decide⟩),
   opAt 2254 .GT,
   opAt 2255 (.Dup ⟨2,by decide⟩),
   opAt 2256 .ADD,
   opAt 2257 .OR]
def blk3013h :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 8065 .JUMPDEST]
def blk3018h :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 8066 (.Dup ⟨15,by decide⟩),
   pushAt 8067 2 2112,
   pushAt 8068 2 2080,
   opAt 8069 .MCOPY]
def blk3026h :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 8070 2 2080,
   opAt 8071 .MLOAD,
   opAt 8072 (.Dup ⟨0,by decide⟩),
   opAt 8073 (.Dup ⟨14,by decide⟩),
   opAt 8074 .SHR,
   opAt 8075 (.Swap ⟨0,by decide⟩),
   pushAt 8076 2 1600,
   opAt 8077 .MLOAD,
   opAt 8078 .SHL,
   pushAt 8079 2 2112,
   opAt 8080 .MLOAD,
   opAt 8081 (.Dup ⟨15,by decide⟩),
   opAt 8082 .SHR,
   opAt 8083 .ADD,
   opAt 8084 (.Dup ⟨15,by decide⟩),
   opAt 8085 (.Swap ⟨0,by decide⟩),
   opAt 8086 (.Dup ⟨14,by decide⟩),
   opAt 8087 (.Dup ⟨0,by decide⟩),
   opAt 8088 (.Dup ⟨14,by decide⟩),
   opAt 8089 (.Dup ⟨5,by decide⟩),
   opAt 8090 .MULMOD,
   opAt 8091 (.Dup ⟨2,by decide⟩),
   opAt 8092 .ADDMOD,
   opAt 8093 (.Dup ⟨0,by decide⟩),
   opAt 8094 (.Swap ⟨1,by decide⟩),
   opAt 8095 .SUB,
   opAt 8096 (.Dup ⟨14,by decide⟩),
   opAt 8097 .MUL,
   opAt 8098 (.Swap ⟨1,by decide⟩),
   opAt 8099 (.Dup ⟨2,by decide⟩),
   pushAt 8100 3 128,
   opAt 8101 .SHR,
   opAt 8102 .MUL,
   opAt 8103 .GT,
   opAt 8104 (.Swap ⟨0,by decide⟩),
   opAt 8105 .SUB,
   opAt 8106 .JUMPDEST,
   pushAt 8107 32 115792089237316195423570985008687907853269984665640564039457584007913129639935,
   opAt 8108 (.Swap ⟨1,by decide⟩),
   opAt 8109 (.Dup ⟨14,by decide⟩),
   opAt 8110 .GT,
   opAt 8111 (.Dup ⟨2,by decide⟩),
   opAt 8112 .ADD,
   opAt 8113 .OR]
def blk3125Unc :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2472 2 2080,
   opAt 2473 .MLOAD,
   opAt 2474 .ADD,
   opAt 2475 .SUB,
   pushAt 2476 2 3223,
   opAt 2477 .JUMPI,
   opAt 2485 .JUMPDEST,
   pushAt 2486 2 2080,
   opAt 2487 .MSTORE]
def blk3125hUnc :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 8216 2 2080,
   opAt 8217 .MLOAD,
   opAt 8218 .ADD,
   opAt 8219 .SUB,
   pushAt 8220 2 3223,
   opAt 8221 .JUMPI,
   opAt 2485 .JUMPDEST,
   pushAt 2486 2 2080,
   opAt 2487 .MSTORE]
def blk3125 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2472 2 2080,
   opAt 2473 .MLOAD,
   opAt 2474 .ADD,
   opAt 2475 .SUB,
   pushAt 2476 2 3223,
   opAt 2477 .JUMPI]
def blkUnc :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  []
def blk3153 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2488 .JUMPDEST,
   pushAt 2489 0 0,
   pushAt 2490 2 2752,
   opAt 2491 .MLOAD]
def blk3157 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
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
   opAt 2513 .MSTORE,
   pushAt 2514 1 31,
   opAt 2515 .NOT,
   opAt 2516 .ADD,
   pushAt 2517 2 2111,
   opAt 2518 (.Dup ⟨1,by decide⟩),
   opAt 2519 .GT,
   pushAt 2520 2 3234,
   opAt 2521 .JUMPI]
def blk3192 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2522 .POP,
   pushAt 2523 2 2080,
   opAt 2524 .MLOAD,
   opAt 2525 (.Dup ⟨1,by decide⟩),
   opAt 2526 .ADD,
   opAt 2527 (.Dup ⟨0,by decide⟩),
   pushAt 2528 2 2080,
   opAt 2529 .MSTORE,
   opAt 2530 .LT,
   opAt 2531 .ISZERO,
   pushAt 2532 2 3228,
   opAt 2533 .JUMPI]
def blk3204 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 2534 2 2080,
   opAt 2535 .MLOAD,
   opAt 2536 (.Dup ⟨0,by decide⟩),
   opAt 2537 .ISZERO,
   opAt 2538 (.Swap ⟨0,by decide⟩),
   opAt 2539 .NOT,
   opAt 2540 (.Swap ⟨0,by decide⟩),
   pushAt 2541 2 10995,
   opAt 2542 .JUMPI]
def blk3253 :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 2478 .ADD,
   opAt 2479 (.Dup ⟨0,by decide⟩),
   opAt 2480 (.Dup ⟨2,by decide⟩),
   opAt 2481 .JUMPI]
def blk3253x :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  []
def blk3125h :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [pushAt 8216 2 2080,
   opAt 8217 .MLOAD,
   opAt 8218 .ADD,
   opAt 8219 .SUB,
   pushAt 8220 2 3223,
   opAt 8221 .JUMPI]
def blk3253h :
    List (Challenge.EvmProof.Stepper.Located runtimeArtifact .Osaka) :=
  [opAt 8222 .ADD,
   opAt 8223 (.Dup ⟨0,by decide⟩),
   opAt 8224 (.Dup ⟨2,by decide⟩),
   opAt 8225 .JUMPI]
theorem jumpDestBigC : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 174 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 132 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 132 = 174 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDest4657 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 2554 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 1996 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 1996 = 2554 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDestNeg4 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 2501 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 1962 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 1962 = 2501 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDestNegT : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 2612 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2032 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 2032 = 2612 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDest4839 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 2866 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2209 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 2209 = 2866 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDestHead4 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 10718 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 8065 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 8065 = 10718 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDest5115 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 3228 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2488 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 2488 = 3228 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDest5121 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 3234 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2492 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 2492 = 3234 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDestLazyStore : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 3223 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2485 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 2485 = 3223 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDestUnc : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 3223 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 2485 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 2485 = 3223 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDest5311 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 10995 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 8262 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : CycleSubmission.Artifact.artifact.instructionPC 8262 = 10995 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
theorem jumpDest2471 : Decode.isValidJumpDest CycleSubmission.Artifact.bytecode 2515 = true := by
  have h := CycleSubmission.Global.Binding.jumpDest 1971 (by rw [CycleSubmission.Artifact.instruction_get]; rfl)
  have hp : runtimeArtifact.instructionPC 1971 = 2515 := by
    rw [CycleSubmission.PCCertificate.selectedPC _ (by decide)]; rfl
  simpa only [hp] using h
end CycleSubmission.Global.Fast
namespace CycleSubmission.Global.Fast
open EvmSemantics EvmSemantics.EVM
end CycleSubmission.Global.Fast
