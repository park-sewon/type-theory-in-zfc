import TTinZFC.ModelExamples
/-! # The two largest examples, translated and checked

Transport and `isZero 0 ≡ tt` are derived in `ModelExamples.lean`. Their proofs are checked here,
in the separate target `LargeExamples`, which `lake build` does not build: building the proof
terms needs about 8.5 GB of memory. Run `lake build LargeExamples`. -/

namespace TTinZFC.ModelExamples

#eval report dTransport
#eval report dIsZero

end TTinZFC.ModelExamples
