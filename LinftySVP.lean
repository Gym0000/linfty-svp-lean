import LinftySVP.Algorithm.Specification
import LinftySVP.Layered.Enumeration.Specification
import LinftySVP.Layered.WordRAMSpec
import LinftySVP.Layered.Assembly.FinalMain
import LinftySVP.Layered.Enumeration.Assembly.Final
import LinftySVP.Layered.WordRAMFinal

/-! # ℓ∞-SVP in Lean 4: entry point

Specifications (statements only):
* `LinftySVP.Algorithm.InfinitySVPSpec` — Theorem 1.1 on the randomized log-cost RAM;
* `LinftySVP.Layered.Enumeration.AllShortestSpec` — Theorem 1.2 on the randomized log-cost RAM;
* `LinftySVP.Layered.WordRAMSpec` — both theorems on the randomized word RAM, and
  `CompiledOutputLawSpec` (compilation preserves the output law).

Final theorems:
* `LinftySVP.Layered.Main.Assembly.theorem_1_1`
* `LinftySVP.Layered.Enumeration.allShortest`
* `LinftySVP.Layered.WordRAMFinal.theorem_1_1_wordRAM`, `theorem_1_1_compiled`,
  `allShortest_wordRAM`, `allShortest_compiled`

This tree is the dependency cone of these theorems. -/
