# Formalization Scope & Barrier Record (`frankl-union-closed`)

## Headline Coverage: 10 of 10 Main Proved Sub-Claims in Pure-Kernel Lean 4 (100%)

All 10 main proved sub-claims across Foundations and Theorems 1–3 are proved
inside the pure Lean 4 kernel (`FranklUnionClosed`, Lean 4 `v4.35.0` + Mathlib
`v4.35.0`, `364` verified public declarations across `4` library modules [`9` `.lean`
files / `13,733` lines in the package], `0 sorry`, `0 admit`, `0 native_decide`,
standard axioms `propext`, `Classical.choice`, `Quot.sound`) and exposed across
**78 compared theorems** in `Challenge.lean` / `Solution.lean` / `comparator.json`
(plus `208` public named sanity theorems in `FranklUnionClosed/Sanity.lean`: `56`
non-vacuity witnesses matching all `56/56` kernel binder-bearing compared theorems
and `76` affirmative + `76` negative definition tests covering all `76/76` public
definitions).

### Closure of Former `|W| = 4` Split (Theorem 3(a))
Earlier audits recorded 9/10 exact + 1/10 split because the exhaustive audit of
all 2,479 non-trivial union-closed bases (`183` $S_4$-orbits) on $|W| = 4$ had
been checked only by exact-integer Python (`65,536`-subset brute-force barrier).
This package eliminates that gap completely via a direct structural proof
(`upset_frankl_card_universe_le_four`, specializing to `upset_frankl_all_w3_bases`
and `upset_frankl_all_w4_bases`): for any union-closed family $\mathcal{G}_0$
with $\emptyset \in \mathcal{G}_0$, $|\mathcal{G}_0| \ge 2$, and
$|U(\mathcal{G}_0)| \le 4$, either $\mathcal{G}_0$ contains a singleton (handled
by `upset_frankl_of_singleton_mem`) or every maximum-frequency atom
$a \in U(\mathcal{G}_0)$ satisfies $|U| \le 2 d_U(a)$ on every upset $U$ of
$\mathcal{G}_0$ (by degree averaging when $\emptyset \in U$, by unioning with a
member containing $a$ when $|\{Y \in U : a \notin Y\}| \le 1$, and via the upward
injection $Y \mapsto \operatorname{insert} a Y$ whenever $\emptyset \notin U$ and
$|\{Y \in U : a \notin Y\}| \ge 2$). No enumeration or `native_decide` is needed.

## Honest External & Open Boundaries (Not Formalized Here)

| Item | Classification | Exact Boundary |
|---|---|---|
| Balla (2011) asymptotic bound $s_k \ge \frac{\log_2 k}{2k}$ (via Reimer 2003) | `external_literature_not_in_mathlib` | Cited in companion prose for asymptotic comparison against our proved $c_{\operatorname{Mod}}(\{\emptyset, [k]\}) = \frac{2}{k+2}$; all 14 exact values for $k = 2 \dots 8$ are proved unconditionally in Lean 4 (`minima_spectrum_k2_to_k8`). |
| Pulaj (2021/2023) linear formula $\operatorname{FC}(3, k) = \lfloor k/2 \rfloor + 1$ | `external_literature_not_in_mathlib` | Cited for contrast against our proved quadratic separation $\operatorname{FC}_{\operatorname{Mod}}(3, k) \ge \binom{k-1}{2} + 1$ (`fcMod_3_quadratic_separation`). |
| Frequency ratio `431/879` of `moduleA293` (prior-work 293-set coatom witness) | `external_literature_not_in_mathlib` | `k9_moduleA293_comparison` proves `|moduleA293| = 293 = |moduleA173| + 120` and `431/879 < 86/173 < 1/2` in Lean 4; our own 173-set refutation `86/173 < 1/2` is proved completely in Lean 4 (`k9_u79_moduleA173_refutation`). |
| Frankl's 1979 Union-Closed Sets Conjecture & arbitrary-base upset-Frankl | `registered_open_problem` | Open problem; not claimed or resolved. |
| Exact quadratic constant of $\operatorname{FC}_{\operatorname{Mod}}(3, k)$ ($k \ge 6$) and open $\operatorname{FC}(r, k)$ values ($\operatorname{FC}(4,9)$, $\operatorname{FC}(5,8)$, $\operatorname{FC}(6,9)$) | `registered_open_problem` | Open problems; not claimed or resolved. |

## Representation & Statement Precision Notes
- `ModLowerBound`/`ModUpperBound` (and `UCM`/`UCMPlus` variants) quantify over
  rational simplex weights `Fin k → ℚ` rather than `Fin k → ℝ`. Because every
  incidence constraint is integral and every Farkas dual uses integer weights,
  the rational and real minimax values coincide.
- `k8_eight_coatom_only_suffices` states the 5-way conjunction `¬ IsFC (k8SixSets G)`
  across the 5 canonical missing-3-edge graphs in `Challenge.lean`; the fact that its
  proof in `MinimaxAndCodim2.lean` uses only the 8 coatom subcubes (zero codimension-2
  subcubes) resides in the proof body rather than as an existential conjunct in the
  statement type.
- Combinatorial domain counts cited in companion prose (`60` non-trivial union-closed
  bases containing `∅` on `Fin 3`, `2,479` on `Fin 4`, `90` modules in `UCM(baseMin 3)`)
  are background cardinalities of the finite domains quantified over universally in
  `upset_frankl_all_w3_bases`, `upset_frankl_all_w4_bases`, and `ucm3_complete_spectrum`;
  those Lean theorems prove the universal statements over every element of each domain
  without asserting the domain cardinalities as conjuncts.
- `witnessF21_certified` states `IsFCExtension (baseMin 3) witnessF21`, cardinality `21`,
  and uniform inside atom degree `10`; the shared 5-set deficit fiber is encoded in
  `witnessF21Spec` via the pair `(213, 3)`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
