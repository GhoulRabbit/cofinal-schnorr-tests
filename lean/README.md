# Clock tests and refinements

[ClockMain.lean](ClockMain.lean) imports all arguments in the namespace ClockTests.

- [ClockGate.lean](ClockGate.lean) proves the cap, increment and fixed point properties of clopen clipping. [ClockTail.lean](ClockTail.lean), [ClockUniversal.lean](ClockUniversal.lean) and [ClockEntrance.lean](ClockEntrance.lean) derive the limsup name, geometric bound for the universal cover and exact comparison of entry time against a function. The escape_iff_dom equivalence concerns the test subfamily indexed by those functions.
- [ClockCategory.lean](ClockCategory.lean) proves category_cover and category_add. The inputs include stable tables and existence of passing packets. The greedy choice, the uniform production of a real or a cover from a deadline and the topological conclusions are in the development.
- [ClockMarker.lean](ClockMarker.lean) covers the active positions and dichotomy for a row. [ClockTrace.lean](ClockTrace.lean), [ClockNested.lean](ClockNested.lean) and [ClockMain.lean](ClockMain.lean) cover the finite intersection bound, compactness and passage from small lists to one trace.
- [ClockFusion.lean](ClockFusion.lean) proves thick_subproduct from a one-coordinate averaging law and supply hypotheses. [ClockRefine.lean](ClockRefine.lean) combines this with the estimate in [ClockRisk.lean](ClockRisk.lean). The assumptions on capital and visibility describe the finite-prefix mean identity and control of finite costs.

The paper gives the effective procedures and checks these hypotheses for the intended distributions and simulations. Program indices, effectiveness of the searches, the basis argument and the final comparison of mass problems are outside the Lean statements.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 82 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

