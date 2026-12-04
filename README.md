# Frankl Union-Closed Picard-FC Theory: Upper-Layer Dichotomy, 3-Set Star Separation, Steiner Transition, Minimax Floors, and Cross-Fiber Seesaw Barriers

Pure-kernel Lean 4 formalization over Mathlib `v4.35.0` packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/frankl-union-closed
- **Repository:** https://github.com/mathdiscoveries/frankl-union-closed
- **License:** Apache-2.0

## Scope

This package proves 78 compared theorems (364 verified public declarations across 4 library modules; 9 `.lean` files / 13,733 lines in the package, plus 208 public named sanity theorems in `FranklUnionClosed/Sanity.lean`) across 10 of 10 main proved sub-claims (Foundations and Theorems 1–3) on Frankl-complete (`FC`) families, Picard directed-closure bounds, global minimax floors, solver-free codimension-2 Farkas dual certificates, and cross-fiber seesaw barriers. It does **not** prove or disprove Frankl's 1979 union-closed sets conjecture.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **R. Morris**, *"FC-families, and improved bounds for Frankl's conjecture"* (`https://doi.org/10.1016/j.ejc.2004.07.012`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Classification of FC-families on n <= 6, bounds n <= 9 / lvertFrvert <= 36, and definition of FC(r, k) (...
- **I. Bošnjak and P. Marković**, *"The 11-element case of Frankl's conjecture"* (`https://doi.org/10.37236/812`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Verification of Frankl's conjecture for ground universe size n <= 11.
- **I. Balla, B. Bollobás, and T. Eccles**, *"Union-closed families of sets"* (`https://doi.org/10.1016/j.jcta.2012.10.005`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Proof of Frankl's conjecture for dense families lvertFrvert >= frac{2}{3} 2^n.
- **D. Duffus**, *"Open problem session"* (in I. Rival (ed.), Graphs and Order, NATO ASI Series C 147, Reidel, Dordrecht, 1985, p. 525 (recording P. Frankl's 1979 union-closed sets conjecture)) — Background source recording the origin of P. Frankl's 1979 union-closed sets conjecture (distinct from the companion paper).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
