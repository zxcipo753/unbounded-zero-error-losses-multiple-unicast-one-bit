# Unbounded Zero-Error Losses in Multiple Unicast and the Value of One Bit

Qian Peng and Peiwei Wu · December 27, 2026

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [MIT license](LICENSE)

## Losses for multiple unicast

The networks are noiseless directed acyclic graphs with independent uniform messages and unrestricted relay functions. Each unicast pair has its own source and sink. A block fails if any demand is decoded incorrectly. We take the coding limit for each fixed graph before varying its size.

Write $C$ for common capacity and $S$ for maximum sum rate, in bits per use. The subscripts distinguish vanishing joint average block error from zero error. For every integer $d\ge 1$, Theorem 1 gives a depth-three network with $k=32^d/4$ unicast pairs and rational capacities satisfying

$$
C_{\mathrm{van}}=1,\qquad S_{\mathrm{van}}\ge k,\qquad
C_0=S_0/k=(47/48)^d.
$$

The common-rate ratio is $(48/47)^d$ and the sum-rate ratio is at least as large. A binary linear code sends $47^d$ bits per message with zero error in $48^d$ uses. For simple depth-three graphs with only unit edges the construction gives $C_{\mathrm{van}}\ge1$ and $(47/48)^d\le C_0\le S_0/k\le (47/48)^d+(5/8)^d$. Section 3.4 gives an optional normalization and extends the polynomial lower bounds to all sufficiently large pair counts. Adding one terminal edge per pair to the rational family gives depth four and fixes both capacity ratios at $(48/47)^d$. Under the stated terminal conventions depth two cannot separate the reliability criteria. With $k$ messages, time sharing bounds the ratio by $k$ on any positive rate ray with positive denominator.

Section 3.5 retains the integer example with repeated demands, $240^d/4$ sources, $C_{\mathrm{van}}=1$ and $C_0=(95/96)^d$.

## One bit over an entire block

| Graph before adding the helper | Vertices | Edges | Vanishing-error common capacity | Zero-error common capacity |
| --- | ---: | ---: | ---: | ---: |
| Four sources, integer capacities | 16 | 26 | $24$ | $191/8$ |
| Four sources, Section 5.2 | 16 | 27 | $c$ | $c-(\delta-3h)/8$ |
| Two unicast pairs | 31 | 67 | $b_*$ | $\le b_*-(\delta-13h)/46$ |

Here $c=41\log_2 3$, $b_*=3c+2\log_2 14$, $h=1/2048$ and $\delta=\tfrac12\log_2(49/48)>30h$.

In the last two rows, a single edge with a binary alphabet for the entire block restores the vanishing-error corner at zero error in the closed region. Without it, every two-pair zero-error code satisfies $r_L+r_R\le 2b_*-(\delta-13h)/23$. The exact two-pair value after deletion is undetermined. Graph sizes are upper bounds. The examples with a binary helper are separate from the growing family in Theorem 1. Under the reachability condition of Section 7.1, a helper with two possible words increases the zero-error common rate by at most a factor of two.

## Build and check

Run from this directory with Tectonic and Python 3.9 or later. The bibliography and diagram are part of the source. Tectonic may fetch standard TeX packages on the first build.

```sh
mkdir -p build
tectonic --keep-logs --outdir build main.tex
python3 -I -B -W error verify.py
```

The rebuilt paper is `build/main.pdf`. The checker uses the standard library and assertions, so leave optimization disabled. A successful run prints `PASS` and exits with status 0. Keep the source beside the checker to include the printed-table comparisons. On macOS and Linux the script measures peak resident memory and checks that it stays below 350 MB. The measured value depends on the platform and interpreter.

## What the program verifies

- The ternary rank calculation is part of the proof. The program constructs the 112 labels, reduces the 70 relations over the field of three elements, and computes all 196 intersection dimensions, both from augmented ranks and directly from direction spaces. It also checks recovery of a point with either choice of the helper bit.
- The field test covers the scalar inputs over the field of eight elements, the unordered-pair probabilities and entropy, and the numerical syndrome bounds.
- The power tests check weighted sums, receiver counts, capacity rounding and selected cuts through power six, address identities through power five, and parent, side and same-group data through power three. The local inequality is checked on seeded binary kernels including stochastic outputs. A separate test checks partial recovery with one known binary component.
- For Section 2.3 the checker tests every basis input and zero for both linear codes. It then encodes and decodes a seeded block for all 256 pairs of the rational network at $d=2$. Each component carries 2,209 bits in 2,304 uses.
- The four-source checks in Sections 4 and 5 cover both symbolic partitions, certified logarithm bounds and the linear code on zero, all ones and every basis input at length eight. A smaller partition exercises the extra edge $L$.
- The graph checks compare printed rows with the specifications and test topology, cuts, selected dependencies and capacities. They also verify the reachability condition in Section 7.1 on both graphs after deletion. Other checks include masking identities, selected chain-rule identities, separate left and right deficit coefficients, list bounds and integer scaling.

General information inequalities, feasibility for all powers, existence by averaging and limiting rate statements are analytic arguments in the paper. The tests do not enumerate general network codes.
