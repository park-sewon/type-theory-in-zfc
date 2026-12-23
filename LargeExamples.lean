import TTinZFC.ModelExamples
/-! # The largest example, translated and checked

`isZero 0 ≡ tt` is derived in `ModelExamples.lean`. Its proof is checked here, in the separate
target `LargeExamples`, which `lake build` does not build: it takes about four minutes and 6 GB of
memory. Run `lake build LargeExamples`. -/

namespace TTinZFC.ModelExamples

#eval report dIsZero

end TTinZFC.ModelExamples
