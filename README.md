# Complete Resolution of the Matthews-Winter Rank-One Conjecture for Pure-State PPT Entanglement Dilution and Exact Minimal Catalyst Dimension

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the complete manuscript, figures, zero-float exact rational verification scripts, 50-digit arbitrary-precision cross-checks, adversarial pytest test suite, and pure-`Init` Lean 4.36.0 formalization resolving Conjecture 16 of Matthews and Winter (*Phys. Rev. A* 78, 012317, 2008; arXiv:0801.4322v7) across all dimensions.

## Main Results

1. **Unconditional Resolution of Matthews-Winter Conjecture 16 (Theorem 1):** Proves $T(K;\lambda) = T_1(K;\lambda)$ for every $K \ge 2$, every Schmidt rank $d \ge 1$, and every pure bipartite state $\rho_\lambda$, with a complete classification of the dual optimal set: unique exact rank-1 optimizer for $d > K$, a one-parameter ray of rank-0 and rank-1 optimizers for $d = K$, and a boundary correction for $d < K$ where the unique dual optimizer is the rank-0 zero matrix $Z^* = 0$.
2. **Closed-Form Primal Optimum and Constructive PPT Channels (Theorem 2):** Gives an explicit closed-form optimal primal matrix $M^* = \frac{1}{K^2 - 1}(\mathrm{diag}(d_1,\dots,d_d) - x x^T)$ proved PSD in one line via Cauchy-Schwarz, yielding explicit CPTP PPT-preserving dilution channels whenever $T(K;\lambda) \le 1$.
3. **One-Shot PPT Cost, Refutation of MW Lemma 7, and Repair of MW Corollary 12 (Theorem 3):** Refutes the false upper bound $(2^{S_{1/2}(\lambda)} - 1)/(K - 1)$ stated in Matthews-Winter Lemma 7, proves the sharp universal envelope $\max((K 2^{S_{1/2}} - 1)/(K^2 - 1), (2^{S_{1/2}} - 1)/(K - 1)) \le T(K;\lambda) \le ((K+1) 2^{S_{1/2}} - 2)/(K^2 - 1)$, and repairs Matthews-Winter Corollary 12 unconditionally.
4. **Exact Minimal Maximally Entangled Catalyst Dimension (Theorem 4):** Proves $c^*(CK;\lambda\otimes u_C) = C c^*(K;\lambda)$ and $\delta(CK;\lambda\otimes u_C) = \delta(K;\lambda)$ for all $C \ge 1, d > K \ge 2$, yielding the exact minimal catalyst dimension $C_{\min}(K;\lambda) = \max(1, \lceil \delta(K;\lambda) / (K - 2^{S_{1/2}(\lambda)}) \rceil)$ for $2^{S_{1/2}(\lambda)} < K$, impossibility for all finite $C$ when $2^{S_{1/2}(\lambda)} \ge K$ ($\rho_\lambda \neq \Phi_K$), and exact $\Theta((K - 2^{S_{1/2}(\lambda)})^{-1})$ divergence.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figures/`: Complete manuscript and vector figures (`paper/make_figures.py` regenerates both figures).
- `verify/verify_zero_float.py`, `verify/certificates.json`: Layer 1 zero-float exact rational verification (AST audit `(0, 0, 0)`), certifying all 7 rational certificates including exact $LDL^T$ PSD checks of full $16\times 16$, $64\times 64$ catalytic, and $4\times 4$ PPT channel operators.
- `verify/hp_check.py`: Layer 2 arbitrary-precision `mpmath` verification (60-digit internal precision, 50 verified decimal digits).
- `tests/test_suite.py`: Layer 3 adversarial `pytest -W error` suite (AST audit, exact certificate regeneration parity, manuscript digit-for-digit parity, branding/hygiene checks, and 7 adversarial negative controls).
- `lean/`: Layer 4 pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, 22 audited theorems depending exclusively on `[propext, Quot.sound]`).

## Reproduction Commands

```bash
# Layer 1: Zero-float exact rational verification
python -W error verify/verify_zero_float.py --check

# Layer 2: 50-digit arbitrary-precision mpmath verification
python -W error verify/hp_check.py

# Layer 3: Adversarial pytest suite and manuscript parity checks
pytest -v -W error tests/test_suite.py

# Layer 4: Pure-Init Lean 4.36.0 build and axiom audit
cd lean
lake build --wfail
lake env lean -DwarningAsError=true AuditAxioms.lean

# Layer 5: Compile manuscript
cd ../paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
