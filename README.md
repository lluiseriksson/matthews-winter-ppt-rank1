# Complete Resolution of the Matthews-Winter Rank-One Conjecture for Pure-State PPT Entanglement Dilution and Exact Minimal Maximally Entangled Catalyst Dimension

**Author:** Lluis Eriksson  
**License:** MIT  

This repository contains the manuscript, figures, zero-float exact rational verification scripts, 80-digit working-precision `mpmath` cross-checks, adversarial pytest regression suite, and pure-`Init` Lean 4.36.0 formalization resolving Conjecture 19 of Matthews and Winter (*Phys. Rev. A* 78, 012317, 2008; journal-version manuscript `arXiv:0801.4322v2`).

## Main Results

1. **Closed-Form Primal Optimum and Constructive PPT Channels (Theorem 1):** Gives an explicit closed-form optimal primal matrix $M^* = \frac{1}{K^2 - 1}(\mathrm{diag}(d_1,\dots,d_d) - x x^T)$ proved PSD in one line via Cauchy-Schwarz, yielding explicit prepared output density operators $G^*$ and CPTP PPT-preserving dilution channels whenever $T_1(K;\lambda) \le 1$.
2. **Resolution of Matthews-Winter Conjecture 19 and Dual Classification (Theorem 2):** Proves $T(K;\lambda) = T_1(K;\lambda)$ and $\mathrm{rank}(Z^*) \le 1$ attainment for every $K \ge 2$, every Schmidt rank $d \ge 1$, and every pure bipartite state $\rho_\lambda$ (extending $T_1$ to $d \le K$ by its rank-1 supremum $(K 2^{S_{1/2}(\lambda)} - 1)/(K^2 - 1)$). On the compressed positive Schmidt support $\mathbb{C}^d \otimes \mathbb{C}^d$, the dual optimizer is unique of exact rank 1 for $d > K$ (Conjecture 19 holds strictly), forms a closed line segment of rank-0 and rank-1 optimizers for $d = K$, and is uniquely the rank-0 zero matrix $Z^* = 0$ for $d < K$ (showing that unrestricted exact rank-1 attainment fails for $d < K$).
3. **One-Shot PPT Cost, Refutation of MW Lemma 10, and Unconditional Proof of MW Corollary 15 (Theorem 3):** Refutes the false upper bound $(2^{S_{1/2}(\lambda)} - 1)/(K - 1)$ stated in Matthews-Winter Lemma 10, proves the explicit affine universal envelope $\max((K 2^{S_{1/2}} - 1)/(K^2 - 1), (2^{S_{1/2}} - 1)/(K - 1)) \le T(K;\lambda) \le ((K+1) 2^{S_{1/2}} - 2)/(K^2 - 1)$, supplies an unconditional proof of Matthews-Winter Corollary 15, and reduces the exact one-shot PPT entanglement cost for every entangled pure state ($d \ge 2$) to testing at most two source ranks $K \in \{\lceil 2^{S_{1/2}(\lambda)} \rceil, \lceil 2^{S_{1/2}(\lambda)} \rceil + 1\}$.
4. **Exact Minimal Maximally Entangled Catalyst Dimension (Theorem 4):** Proves $c^*(CK;\lambda\otimes u_C) = C c^*(K;\lambda)$ and $\delta(CK;\lambda\otimes u_C) = \delta(K;\lambda)$ for all $C \ge 1, d > K \ge 2$, yielding the exact minimal maximally entangled catalyst dimension $C_{\min}(K;\lambda) = \max(1, \lceil \delta(K;\lambda) / (K - 2^{S_{1/2}(\lambda)}) \rceil)$ for $2^{S_{1/2}(\lambda)} < K$, impossibility for all finite $C$ when $2^{S_{1/2}(\lambda)} \ge K$ ($\rho_\lambda \neq \Phi_K$), and exact $\Theta((K - 2^{S_{1/2}(\lambda)})^{-1})$ divergence along every fixed-rank family approaching $2^{S_{1/2}} \uparrow K$ with uniformly bounded minimum Schmidt coefficient $\lambda_1 \ge \eta > 0$ (while showing that this nondegeneracy hypothesis is essential).

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figures/`: Complete manuscript and vector figures (`paper/make_figures.py` regenerates both figures).
- `verify/verify_zero_float.py`, `verify/certificates.json`: Layer 1 zero-float exact rational verification (AST audit `(0, 0, 0)`), certifying all 7 rational certificates, full $M^*$ matrices, and exact $LDL^T$ PSD checks of the full $16\times 16$, $64\times 64$ catalytic, and $4\times 4$ prepared output density operators $G^*$ and their PPT matrices.
- `verify/hp_check.py`: Layer 2 arbitrary-precision `mpmath` verification (80-digit working precision, `< 1e-55` error tolerance against exact rationals, independent $c^*$ computation, all catalytic crossings, and full `eigsy` spectra for the $16\times 16$, $64\times 64$ catalytic, and $4\times 4$ output density operators).
- `tests/test_suite.py`: Layer 3 regression and adversarial `pytest -W error` suite (AST audit, exact certificate regeneration parity, certificate-scoped Appendix A parity, branding/hygiene checks, and adversarial controls).
- `lean/`: Layer 4 pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, 24 audited declarations depending exclusively on `[propext, Quot.sound]`).

## Reproduction Commands

```bash
# Layer 1: Zero-float exact rational verification
python -W error verify/verify_zero_float.py --check

# Layer 2: 80-digit working-precision mpmath verification
python -W error verify/hp_check.py

# Layer 3: Regression and adversarial pytest suite
pytest -v -W error tests/test_suite.py

# Layer 4: Pure-Init Lean 4.36.0 build and strict axiom audit (24 declarations)
cd lean
lake build --wfail
lake env lean -DwarningAsError=true AuditAxioms.lean

# Layer 5: Compile manuscript
cd ../paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
