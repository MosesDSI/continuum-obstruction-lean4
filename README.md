# Continuum Obstructions vs. Discrete Resolution in Zero-Axiom Lean 4

[![8-Gate Zero-Axiom Audit](https://github.com/MosesDSI/continuum-obstruction-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/MosesDSI/continuum-obstruction-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25772118.svg)](https://doi.org/10.5281/zenodo.25772118)

**Self-contained, zero-Mathlib, zero-axiom Lean 4 (`v4.33.1`) formalization** putting continuous-first assumptions directly to the kernel under zero-axiom, zero-`Quot`, zero-`NatOps` restrictions — proving **at true `0` axioms (`[]`)** that continuous-first total order, order decidability, `≤`-linearity, the Intermediate Value Theorem, and Dedekind LUB completeness imply non-constructive omniscient principles (`LPO`, `LLPO`, `WLPO`), side by side with exact zero-axiom discrete resolutions (`QExt`, rational measurement-gap floor `1/(2 d b²)`, discrete cut resolution, and exact norm-$1$ Pell contraction without equilibrium on `(30, 33, 110)` and `2`).

- **Kernel footprint:** **`1,132` target constants (`1,267` full transitive closure including `135` core `Init` constants across strictly `5` `Init` modules) · `0` axioms (`[]`) · `0` transitive `NatOps` · `0` lexical hits**
- **Statement & TCB audit:** [`STATEMENT_AUDIT.md`](STATEMENT_AUDIT.md)
- **Zero-custom-tool stock-Lean check:** `lake env lean --trust=0 RefereeCheck.lean` (re-typechecks all `.olean`s at zero trust and confirms `16/16` headline theorems depend on zero axioms)

---

## Series Map (4-Volume Lean 4 Architecture)

| Volume | Repository | Scope & Footprint | Role in the Series |
|---|---|---|---|
| **0. Umbrella Monograph** | [`MosesDSI/primitive-reflexivity-lean4`](https://github.com/MosesDSI/primitive-reflexivity-lean4) | Broad Primitive Reflexivity formalization (Lean 4 + Mathlib) | Originating discrete-first ontology, Wave-Trap `(30, 33)` architecture, and initial `OrderObstruction.lean`. |
| **1. Concrete 2D/4D Baseline** | [`MosesDSI/ordered-rational-pairs-lean4`](https://github.com/MosesDSI/ordered-rational-pairs-lean4) ([DOI `10.5281/zenodo.25766605`](https://doi.org/10.5281/zenodo.25766605)) | Explicit 2D `QPair` & 4D `QQuad` `(30, 33)` (`978` consts, `0` axioms, `0` `NatOps`, 6 gates) | Hands-on zero-axiom 2D/4D ordered fields, `N4` Boolean decidability, $V_4$ symmetry, and 4D $\not\to$ 2D $\not\to$ 1D obstructions. |
| **2. Universal $k$-Generator Tower** | [`MosesDSI/multiquadratic-tower-lean4`](https://github.com/MosesDSI/multiquadratic-tower-lean4) ([DOI `10.5281/zenodo.25770167`](https://doi.org/10.5281/zenodo.25770167)) | Universal inductive tower $\mathbb{Q}(\sqrt{d_1},\dots,\sqrt{d_k})$ (`1,177` target / `1,340` transitive consts, `0` axioms, `0` transitive `NatOps`, 8 gates) | Generalizes Volume 1 for all $k \ge 1$ via `OrderedSetoidField` + `QExt`, Besicovitch induction, $(\mathbb{Z}/2)^k$ Galois group, and stronger $\mathbb{Q}$-anchored obstruction. |
| **3. Continuum Obstructions vs. Discrete Resolution *(this repo)*** | **`MosesDSI/continuum-obstruction-lean4`** ([DOI `10.5281/zenodo.25772118`](https://doi.org/10.5281/zenodo.25772118)) | Zero-axiom Brouwerian obstructions (`LPO`/`LLPO`/`WLPO`) vs. discrete measurement gap, cut resolution & norm-$1$ Pell contraction (`1,132` target / `1,267` transitive consts, `0` axioms, `0` transitive `NatOps`, **8 gates**) | Proves directly in the kernel *why* continuous-first order, IVT, and LUB completeness cannot pass without non-constructive axioms, contrasted side by side with zero-axiom discrete resolution & non-equilibrium norm conservation. |

---

## 1. What This Package Proves at True `0` Axioms (`[]`)

### Side A — Why Continuous-First Assumptions Break Under Zero-Axiom Restrictions (`BrouwerianObstructions.lean`)
Over regular Bishop Cauchy sequences (`RegCauchy`, zero `Quot`, zero `NatOps`), we prove at **`0` axioms (`[]`)**:
1. **`cauchy_trichotomy_implies_LPO`:** Total-order trichotomy (`x < y ∨ x = y ∨ y < x`) on regular Cauchy reals implies **`LPO`** (an uncomputable halting oracle on all `Nat → Bool` streams).
2. **`cauchy_order_decidable_implies_LPO`:** No total Boolean order oracle `ltBool : RegCauchy → RegCauchy → Bool` can exist without **`LPO`**.
3. **`cauchy_le_total_implies_LLPO`:** Linearity of `≤` (`x ≤ y ∨ y ≤ x`) on regular Cauchy reals implies **`LLPO`**.
4. **`ivt_implies_LLPO`:** Even the **2-Lipschitz Intermediate Value Theorem** on `[-1, 1]` implies **`LLPO`**.
5. **`lub_completeness_implies_WLPO`:** Dedekind Least Upper Bound completeness on non-empty bounded subsets of `[0, 1]` implies **`WLPO`**.

### Side B — What Discrete Rational Pairs Achieve at True `0` Axioms (`DiscreteResolution.lean`)
Under the **exact same** zero-axiom, zero-`Quot`, zero-transitive-`NatOps` restrictions:
1. **Exact Rational Measurement Residue Floor (`rational_measurement_gap`):** For any `NoRatSqrt d` and any rational readout `r = a / b` (`0 < r ≤ d`), `|√d - r| > 1 / (2 d b²)`. Every finite-resolution rational projection leaves a strictly positive, exact algebraic gap.
2. **Exact Discrete Cut Resolution (`field_cut_open`, `qext_cut_resolved`, `qext_second_cut_still_open`):** `x² - d` changes sign on `QRat` with no rational root, resolves cleanly via `ExtPair.gen` in `QExt` (zero `ℝ`, zero `LLPO`), while any independent cut `x² - d₂` remains open in `QExt Q d₁`.
3. **Exact Norm-$1$ Opposed Contraction Without Equilibrium (`pell_contraction_conserves_norm`):** For any Pell unit $u^2 = d v^2 + 1$ ($u \ge 2, v \ge 1$), the opposed conjugate powers $\bar{\epsilon}^n = (u - v\sqrt{d})^n$ satisfy for **every** $n \in \mathbb{N}$:
   - **Norm conservation (zero ground dump):** $N(\bar{\epsilon}^n) = 1$
   - **Exact invertibility (zero information loss):** $\epsilon^n \cdot \bar{\epsilon}^n = 1$
   - **Never reaches static equilibrium (`0`):** $0 < \bar{\epsilon}^{n+1} < \bar{\epsilon}^n \le 1$
   - **Shrinks strictly below every dyadic threshold:** $\bar{\epsilon}^{n+1} < 1 / 2^{n+1}$
   - Instantiated on the live Wave-Trap units: **`d = 30` with `(11, 2)`**, **`d = 33` with `(23, 4)`**, **`d = 110` with `(21, 2)`**, and benchmark **`d = 2` with `(3, 2)`**.

---

## 2. Direct Map to Headline Theorems

| Result | Lean Identifier | Module & Line |
|---|---|---|
| Regular Bishop Cauchy reals (zero `Quot`) | `invPow2`, `RegCauchy`, `cauchyEq`, `cauchyLt`, `cauchyLe` | [`BrouwerianObstructions.lean#L25`](ContinuumObstruction/BrouwerianObstructions.lean#L25), [`#L82`](ContinuumObstruction/BrouwerianObstructions.lean#L82), [`#L101-L109`](ContinuumObstruction/BrouwerianObstructions.lean#L101-L109) |
| Cauchy trichotomy & decidability $\implies$ `LPO` | `LPO`, `cauchy_trichotomy_implies_LPO`, `cauchy_order_decidable_implies_LPO` | [`BrouwerianObstructions.lean#L306`](ContinuumObstruction/BrouwerianObstructions.lean#L306), [`#L383`](ContinuumObstruction/BrouwerianObstructions.lean#L383), [`#L442`](ContinuumObstruction/BrouwerianObstructions.lean#L442) |
| `≤`-linearity & 2-Lipschitz IVT $\implies$ `LLPO` | `LLPO`, `cauchy_le_total_implies_LLPO`, `shelfCauchy`, `ivt_implies_LLPO` | [`BrouwerianObstructions.lean#L496`](ContinuumObstruction/BrouwerianObstructions.lean#L496), [`#L634`](ContinuumObstruction/BrouwerianObstructions.lean#L634), [`#L924`](ContinuumObstruction/BrouwerianObstructions.lean#L924), [`#L1054`](ContinuumObstruction/BrouwerianObstructions.lean#L1054) |
| Dedekind LUB completeness $\implies$ `WLPO` | `WLPO`, `lub_completeness_implies_WLPO` | [`BrouwerianObstructions.lean#L1153`](ContinuumObstruction/BrouwerianObstructions.lean#L1153), [`#L1158`](ContinuumObstruction/BrouwerianObstructions.lean#L1158) |
| Exact `1 / (2 d b²)` rational measurement floor | `rational_measurement_gap` | [`DiscreteResolution.lean#L85`](ContinuumObstruction/DiscreteResolution.lean#L85) |
| Discrete polynomial cut resolution | `cutPoly`, `field_cut_open`, `qext_cut_resolved`, `qext_second_cut_still_open` | [`DiscreteResolution.lean#L271`](ContinuumObstruction/DiscreteResolution.lean#L271), [`#L274`](ContinuumObstruction/DiscreteResolution.lean#L274), [`#L299`](ContinuumObstruction/DiscreteResolution.lean#L299), [`#L307`](ContinuumObstruction/DiscreteResolution.lean#L307) |
| Norm multiplicativity & Pell non-equilibrium contraction | `extPair_norm_mul`, `pell_contraction_conserves_norm`, `pell_30/33/110/2_contraction_conserves_norm` | [`DiscreteResolution.lean#L319`](ContinuumObstruction/DiscreteResolution.lean#L319), [`#L420`](ContinuumObstruction/DiscreteResolution.lean#L420), [`#L756-L809`](ContinuumObstruction/DiscreteResolution.lean#L756-L809) |
| Master side-by-side contrast theorem | `continuum_obstruction_vs_discrete_resolution` | [`DiscreteResolution.lean#L811`](ContinuumObstruction/DiscreteResolution.lean#L811) |

---

## 3. Clean-Room Verification (8 Automated Gates + Stock-Lean Referee Check)

```bash
# Fastest stock-Lean zero-trust check (zero custom tools):
lake build && lake env lean --trust=0 RefereeCheck.lean

# Full 8-gate clean-room audit:
./verify_all.sh      # Linux / macOS
.\verify_all.ps1     # Windows PowerShell
```

---

## 4. Authorship, Contributors & Verification Statement

- **Author & Principal Investigator:** **Jonathon Pearson (`MosesDSI`)** — conceived and directed the discrete-first critique of continuous-first axioms, the side-by-side Brouwerian obstruction vs. discrete resolution architecture (`1/(2 d b²)` floor, polynomial cut resolution, norm-$1$ Pell contraction on `(30, 33, 110)` and `2`), and the 8-gate zero-axiom / zero-transitive-`NatOps` clean-room audit standard.
- **Formalization Contributor:** **Google Gemini (via Antigravity)** — Lean 4 (`v4.33.1`) proof engineering across all 6 modules and hardened 8-gate clean-room audit automation. See [`ACKNOWLEDGMENTS.md`](ACKNOWLEDGMENTS.md).
- **Ground truth:** No claim relies on trust in an AI or in prose. Every one of the `1,132` target constants and `1,267` transitive-closure constants is checked directly by the Lean 4 `v4.33.1` kernel (`--trust=0`) with empty axiom footprint (`[]`) and zero transitive `NatOps`.

## License
[MIT](LICENSE)
