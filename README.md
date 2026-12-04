# Extremal Stabilizer Rényi Entropy of Quantum Hypergraph States

**Parity-Split Dickson Ceilings, Exact $\mathrm{GL}(n,2)$-Orbit Classification Through $n=7$, Cubic Norm Saturation, and Random-Alternating Concentration**

Author: **Lluis Eriksson** (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

## Highlights

1. **All-$\alpha$ Derivative-Rank Formula & Parity-Split Dickson Ceiling (Theorem 2.1):**
   For every $3$-uniform quantum hypergraph state $|\psi_H\rangle$ ($H \in \mathcal{H}_3(n)$) and Rényi order $\alpha > 0$,
   $$M_\alpha(|\psi_H\rangle) = \frac{1}{1-\alpha}\log_2\!\left(\frac{1}{2^n}\sum_{a\in\mathbb{F}_2^n} 2^{(1-\alpha)\operatorname{rank}(A_a)}\right), \qquad M_1(|\psi_H\rangle) = \frac{1}{2^n}\sum_{a\in\mathbb{F}_2^n} \operatorname{rank}(A_a).$$
   Because $A_a \in \operatorname{Alt}_n(\mathbb{F}_2)$ satisfies $A_a a = 0$ and has even rank $\le 2\lfloor(n-1)/2\rfloor$, odd $n$ obeys $M_2 \le n - \log_2(3 - 2^{1-n})$ while even $n$ obeys the strictly tighter bound $M_2 \le n - \log_2(5 - 4\cdot 2^{-n})$ ($\log_2(5/3)\approx 0.737$-bit parity deficit).

2. **4-Qubit Quartic Magic Paradox & Exact $n=5$ Hodge Exhaustion (Theorem 3.1):**
   Across all $65{,}536$ four-qubit Boolean hypergraph states ($\mathrm{RM}(4,4)/\mathrm{RM}(2,4)$), $2^{-M_2} \in \{1,\, 197/512,\, 11/32\}$ with multiplicities $(1, 16, 15)$: adding a degree-$4$ $C^3 Z$ gate **strictly lowers** $M_2$ from $\log_2(32/11)\approx 1.5406$ to $\log_2(512/197)\approx 1.3779$. At $n=5$, Hodge duality collapses all $1{,}024$ hypergraphs into $3$ orbits with $\max M_2 = \log_2(128/23)\approx 2.4764$.

3. **Infinite Cubic Norm Family & Exact $n=6$ Dickson Saturation (Theorem 4.1):**
   For every $k \ge 1$ ($n=3k$), $f_{3k}(x) = \operatorname{Tr}_{\mathbb{F}_{2^{3k}}/\mathbb{F}_2}(x^{1+2^k+2^{2k}})$ has constant derivative rank $2k$. At $k=2$ ($n=6$), it achieves **exact $100\%$ even-Dickson saturation** ($2^{-M_2} = 79/1024$, $M_2 \approx 3.69622$). In the same $\mathrm{GL}(6,2)$ orbit $\mathcal{O}_5$, $f_6^{(5)} = x_0 x_1 x_2 + x_0 x_4 x_5 + x_1 x_3 x_5 + x_2 x_3 x_4 + x_3 x_4 x_5$ achieves the provably minimal $5$ coordinate hyperedges (all $75$ two-regular $4$-triple hypergraphs ruled out; allowing CNOT conjugation lowers the alternating tensor rank to $3$ CCZ gates).

4. **Complete 12-Orbit $\mathrm{GL}(7,2)$ Classification ($34.36$ Billion States), Double Collisions & Sharp $\alpha_c = 7/2$ Phase Transition (Theorem 5.1):**
   - The derivative-rank profile is a **complete $\mathrm{GL}(n,2)$-orbit invariant for all $n \le 7$**.
   - Single-point $M_2$ has two exact collisions: $\mathcal{O}_6 \sim \mathcal{O}_8$ (a **double-collision pair** tying at BOTH $\alpha = 2$ and $\alpha = 5/2$ via $(x-1)(4x-1)(8x-1)$) and $\mathcal{O}_9 \sim \mathcal{O}_{10}$ [Fano] (crossing uniquely at $\alpha = 2$).
   - Exactly **two** orbits are Pareto-optimal across $\alpha \in (0,\infty)$: the rare ($1.29\%$, $6$-hyperedge) orbit $\mathcal{O}_{12}$ ($M_2 = \log_2(1024/37) \approx 4.79055$) uniquely maximizes $M_\alpha$ for $0 < \alpha < 7/2$, whereas the open dense ($39.42\%$, $8$-hyperedge) $G_2(2)$ orbit $\mathcal{O}_{11}$ uniquely maximizes $M_\alpha$ for all $\alpha > 7/2$, governed by $P_{12}(x) - P_{11}(x) = x(1-x)(1-32x)$ ($x = 4^{1-\alpha}$) with exact tie $2^{-5/2 M_{7/2}} = 1089/2^{17} = 33^2/2^{17}$.

5. **Exact All-Integer-$\alpha$ Random-Alternating Moments & Real-$\alpha > 2$ Concentration (Theorem 6.1):**
   $$\mathbb{E}_{H \sim \mathcal{H}_3(n)}\!\left[2^{-M_2(|\psi_H\rangle)}\right] = \frac{7}{2^n} - \frac{14}{4^n} + \frac{8}{8^n},$$
   pinning $\max M_2$ within $O(1)$ bits of the Dickson ceiling for all $n$, while Hölder interpolation + Markov's inequality prove $M_\alpha(|\psi_H\rangle) = \frac{n}{\alpha-1} - O_\alpha(2^{-(\alpha-2)n/2})$ with probability $1 - O_\alpha(2^{-(\alpha-2)n/2})$ for every real $\alpha > 2$.

## Reproducibility & Verification

```bash
# 1. Exact zero-float Python verification & pytest (6/6 tests)
python scripts/verify_hypergraph_sre.py
pytest -v

# 2. Standalone Lean 4.36.0 verification (27 declarations, 0 sorry, core axioms only)
cd lean
lean -DwarningAsError=true -o HypergraphSreChasm.olean HypergraphSreChasm.lean
LEAN_PATH="$PWD" lean -DwarningAsError=true AuditAxioms.lean
```

## License

- Manuscript (`paper/`): CC-BY-4.0
- Code and Lean 4 formalization (`scripts/`, `tests/`, `lean/`): MIT
