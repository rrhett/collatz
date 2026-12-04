# A Layer-Induced Reduction of the Collatz Map

**Author:** Rhett S. Robinson
**Manuscripts (Latest PDF builds — [All releases](https://github.com/rrhett/collatz/releases)):**
- **Working Preprint:** [`robinson_nonexistence_of_collatz_cycles.pdf`](https://github.com/rrhett/collatz/releases/download/latest/robinson_nonexistence_of_collatz_cycles.pdf) — focused working preprint on the nonexistence of nontrivial Collatz cycles with at most 88 higher-layer visits.
- **Research Manuscript (overall status):** [`layer_induced_collatz.pdf`](https://github.com/rrhett/collatz/releases/download/latest/layer_induced_collatz.pdf) — comprehensive research monograph documenting the full status of the layer-induced framework, including the $h$-cycle bounds as well as broader structural results reproduced within this framework (such as $\mathbb{Z}_3$/$\mathbb{Z}_2$ measure duality and the unconditional $\Omega(N^{2/3})$ density bound).

This repository contains the manuscripts and zero-dependency Lean 4 formalization for a **layer-induced return-time reduction** $\Phi : \mathbb{Z}_{\ge 0} \to \mathbb{Z}_{\ge 0}$ of the odd Collatz (Syracuse) map, together with formally verified partial results on cycle elimination, power-law density, and $p$-adic duality.

> **Scope & Honesty Note:** This project does **not** prove the Collatz Conjecture. The induced map $\Phi$ is dynamically conjugate to a first-return version of the Syracuse map and inherits its classical barriers (a fat Cantor complement in $\mathbb{Z}_3$, the $\approx 0.84$ Krasikov–Lagarias LP ceiling, conjugacy to Tao's $3$-adic mixing, and the Baker/bounded-$h$ cycle barrier). Its contributions are a clean algebraic/combinatorial packaging, a genuine generalization of Simons–de Weger $m$-cycle bounds to $h$-cycles with arbitrarily many $L_1$ steps, an unconditional $\Omega(N^{2/3})$ density proof on $\mathbb{Z}/81\mathbb{Z}$, and a self-contained pure Lean 4 formalization.

---

## Main Results

1. **Layer Partition, Rigidity, and Exact Enumeration (`Basic`, `Layers`, `Basins`, `PrimitiveMaps`, `Barrier`, `Rigidity`, `Combinatorics`):**
   - Every odd integer belongs to a unique layer $L_n(k)$ and descends deterministically in $n-1$ odd steps into $L_1$, inducing $\Phi : \mathbb{Z}_{\ge 0} \to \mathbb{Z}_{\ge 0}$ with disjoint backward generations $A_i$ such that $\text{CC} \iff \bigcup_{i \ge 0} A_i = \mathbb{Z}_{\ge 0}$.
   - Every achievable reverse composition $F(k) = (2^a k + h)/3^m$ satisfies the barrier $3h < 2^a - 3^m$ and $|h| < \frac{5}{72} 2^a 3^m$, making $F$ uniquely determined by its $(\bmod 3^m, \bmod 2^a)$ residue classes via balanced CRT.
   - Compositions $\Sigma^*(A, M)$ biject via run-length encoding with $\{0,1\}^{A-2}$ of Hamming weight $M-1$, giving $|\Sigma^*(A, M)| = \binom{A-2}{M-1}$.

2. **$\mathbb{Z}_3$/$\mathbb{Z}_2$ Measure Duality (`Cycles`, `SievePlateau`):**
   - Shrinking compositions ($2^A < 3^M$) are dense in $\mathbb{Z}_3$, yet their union has $3$-adic Haar measure strictly $< 0.94$ (leaving a nowhere-dense fat Cantor set of positive measure).
   - Dually, in $\mathbb{Z}_2$, the Haar measure of shrinking cylinders at level $A$ decays exponentially ($\le A (49/50)^A$), recovering Terras's almost-all drop theorem for $\Phi$.

3. **Generalized $h$-Cycle Bounds (`CycleBounds`, `H2Cycles`, `GeneralHCycles`, `HercherBootstrap`):**
   - Shifting by $-1$ via $k = (x-1)/8$ flips the error sign on $L_1$ steps ($h_j \ge 0 \implies 2^a k \le 3k'$), so all $L_1$ steps drop out of the cycle product inequality.
   - Parameterizing cycles by the number $h$ of higher-layer ($L_2+$) visits (where the Simons–de Weger peak count always satisfies $m_{\mathrm{SdW}} \ge h$, while $r$ arbitrary $L_1$ steps drop out):
     - **Unconditional $x_{\min}$ bound:** $2^A x_{\min}^h < 3^M (x_{\min} + 2)^h$ and $L_1$-contraction $2^{2M - N - h} < 3^{M - h}$.
     - **Universal $h$-step exponential bound:** $2^A (2^{x-1}-1)^h < 3^M (2^{x-1})^h$ for $(27^h - 17^h)x \le 10 \cdot 17^{h-1} N$ (via backward $k$-propagation and valley coupling).
     - **Arc-partition mixed $(x_{\min}, y)$ bound:** Partitioning a cycle at its bad visits limits $x_{\min}$-bounded visits to at most $b_{\max}$ whenever $((27^{h_2} - 17^{h_2}) + 10\cdot 17^{h_2-1} b_{\max}) y \le 10\cdot 17^{h_2-1} N$.
     - **No $h \in \{1, 2, 3\}$ cycles** (modulo Rhin 1987, with **no** external $x_{\min}$ assumption), strictly generalizing Steiner (1977) and Simons (2005) to arbitrarily large $m_{\mathrm{SdW}}$.
     - **No $h \le 88$ cycles** under Barina ($x_{\min} \ge 2^{71}$) + Rhin (1987) via an 8-round Hercher-style continued-fraction bootstrap (upgrading the one-shot $h \le 75$ bound).

4. **Unconditional $\Omega(N^{2/3})$ Power-Law Density (`PowerLawDensity`, `PowerLawTwoThirds`):**
   - Merging principal ($8k+1$) and dual ($16k+3$) $(4x+1)$-orbits eliminates the dead $0 \bmod 3$ residue class of standard odd Collatz.
   - Pure-`Nat` signed-lag Krasikov–Lagarias telescoping on $\mathbb{Z}/81\mathbb{Z}$ (46 maps including 4 shrinking maps) proves unconditionally that $|\{1 \le k \le N : k \in \bigcup A_i\}| = \Omega(N^{2/3})$ (following an expanding-only $\Omega(\sqrt{N})$ warm-up on $\mathbb{Z}/9\mathbb{Z}$).

---

## Repository Layout

```text
.
├── paper/
│   ├── robinson_nonexistence_of_collatz_cycles.tex  # Working preprint (CC-BY-4.0)
│   ├── layer_induced_collatz.tex                    # Overall research manuscript (CC-BY-4.0)
│   ├── references.bib                               # Bibliography (for layer_induced_collatz.tex)
│   └── Makefile                                     # Builds both PDFs
├── lean/                           # Pure Lean 4.36.0 formalization (0 Mathlib, 0 sorrys, GPLv3)
│   ├── lean-toolchain
│   ├── lakefile.toml
│   ├── CollatzLean.lean
│   └── CollatzLean/                # 16 verified modules
├── scripts/
│   └── verify_rhin_cutoffs.py      # 100-digit stdlib check of Rhin (1987) & Barina cutoffs (GPLv3)
└── .github/workflows/ci.yml        # Automated `lake build`, cutoff verification, and PDF releases
```

---

## Building & Verifying

### Lean 4 Formalization (Zero Dependencies)
Requires [Lean 4](https://leanprover-community.github.io/get_started.html) (`v4.36.0`, managed automatically by `elan` via `lean/lean-toolchain`):
```bash
cd lean
lake build
```
All 17 modules build across 38 jobs with 0 warnings and 0 `sorry`s.

### Analytic Cutoff Verification (Rhin 1987 + Barina)
Uses only the Python 3 standard library (`decimal`, `math`):
```bash
python3 scripts/verify_rhin_cutoffs.py
```

### LaTeX Manuscripts
Pre-built PDFs are published automatically via GitHub Actions on [Releases](https://github.com/rrhett/collatz/releases) (latest rolling builds: [`robinson_nonexistence_of_collatz_cycles.pdf`](https://github.com/rrhett/collatz/releases/download/latest/robinson_nonexistence_of_collatz_cycles.pdf) and [`layer_induced_collatz.pdf`](https://github.com/rrhett/collatz/releases/download/latest/layer_induced_collatz.pdf)). To compile locally:
```bash
cd paper
make        # builds both PDFs
make jis    # builds only the working JIS preprint
```

---

## AI Assistance & Verification Disclosure

The layer-induced Collatz framework, original conjecture ledger, and research direction are the author's. AI research and formalization assistants (primarily Google Antigravity / Gemini) were used extensively to explore proof strategies, write and debug the Lean 4 formalization, author the cutoff-verification script, and assist in drafting and editing the manuscript.

- **Independent verification:** Every theorem in `lean/` (modulo the explicitly passed hypotheses for Rhin 1987 and Barina 2025) is machine-checked by the Lean 4.36.0 kernel with zero `sorry`s and zero external library dependencies.
- **Author responsibility:** The author has reviewed the formal theorem statements, verification script, and manuscript, and retains full responsibility for all content and any errors.

---

## License

- **Code** (`lean/` and `scripts/`): GNU General Public License v3.0 ([`LICENSE`](LICENSE)).
- **Manuscripts** (`paper/`): Creative Commons Attribution 4.0 International ([`paper/LICENSE`](paper/LICENSE)).
