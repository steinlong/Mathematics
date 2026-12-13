# Crystallization for the Planar Lennard–Jones Potential

**Chenlong Yue** · Beijing Normal University  
Exploratory draft for discussion · 12 December 2026 · Computational checks repeated on 13 December 2026

[Read the draft (PDF, 33 pages)](Crystallization_for_the_Planar_Lennard_Jones_Potential.pdf) · [LaTeX source](Crystallization_for_the_Planar_Lennard_Jones_Potential.tex) · [Reproduce the finite checks](#computational-supplement)

## Why I asked this question

What drew me to crystallization was spontaneous symmetry breaking. **If the interaction depends only on distance, why should a crystal have preferred directions?** Rotating the whole configuration leaves its energy unchanged, yet a triangular lattice singles out six nearest-neighbor directions.

Two works prompted me to explore this question.

- OpenAI, [*An atomic certificate for triangular-lattice universal optimality*](https://github.com/openai/math/tree/main/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026).
- Matthew J. Colbrook, [*The bulk energy of the planar Lennard–Jones potential*](https://doi.org/10.5281/zenodo.23835694).

## How this draft was produced

My contribution was to formulate specific questions after reading these works and put them to OpenAI's GPT. GPT generated the proposed mathematical arguments and drafted the text in response. I am sharing this material for critical discussion.

I used OpenAI Codex to rerun the accompanying Python script. The finite checks C1–C4 passed at both 320-bit and 512-bit precision. The implementation, the passage to infinitely many interpolation nodes and the geometric deductions each require separate review.

I welcome questions, corrections and independent checks. Please mention the section, equation or line of code you are commenting on. [Open a GitHub issue](https://github.com/steinlong/Mathematics/issues/new?title=%5BPlanar%20Lennard-Jones%5D%20) · [Email me](mailto:aystl271828@163.com)

## The model

Two particles interacting through the Lennard–Jones potential

$$
V(r) = r^{-12} - 2r^{-6}, \qquad r>0,
$$

prefer a separation of $1$. In a triangular crystal, attraction from more distant neighbors reduces the optimal spacing to about $0.99019$.

## Proposed results for periodic crystals and free clusters

For **periodic configurations**, the draft identifies the optimally scaled triangular lattice as the unique minimizer of energy per particle, up to rigid motions. The comparison allows any number of particles in the period cell and includes all periodic images.

For a **free cluster** of $N$ particles, let $E_N$ be the minimum energy and $e_\ast$ the optimal bulk energy per particle. The energy cost of the free boundary is of order $\sqrt{N}$.

$$
c\sqrt{N} \le E_N - N e_\ast \le C\sqrt{N}.
$$

Two estimates describe the geometry of a free minimizer.

- **Local order.** Fix a number of neighbor shells and a positive tolerance. Around all but $O(\sqrt{N})$ particles, these shells agree with the triangular lattice to within that tolerance. Each neighborhood may be rotated separately.
- **Deviation from a fixed lattice.** For every placement of the optimal lattice and all sufficiently large $N$, at least $c\sqrt{N}$ particles lie more than a fixed distance $\eta>0$ from that lattice.

## A question for discussion

**Can one orientation describe almost all particle neighborhoods in a large free minimizer?** Section 10.1 puts two patches of triangular lattice side by side, each at a different angle. Almost every particle sees a triangular neighborhood, yet the two orientations persist as the patches grow. The energy excess is still of order $\sqrt{N}$.

Section 10.2 asks what the stronger assumption of exact energy minimization implies. I would be particularly interested in arguments that could rule out two competing orientations in that setting.

## Reading guide

The central identity splits the excess energy into two nonnegative terms. One restricts the possible pair distances at equality. The other, controlled by Fourier positivity, constrains the interactions around each particle.

| Question | Where to look |
| --- | --- |
| How does a sharp Fourier bound force six nearest neighbors? | §2 |
| How does the minimum energy depend on density, including crystal–vacuum coexistence? | §3 |
| How does excess energy control local defects and the macroscopic cluster? | §§4–5 |
| Why does boundary relaxation lower the surface energy? | §6 |
| How are the Fourier comparison functions constructed? | §§7–9 |
| What remains open about orientation, surface energy and limiting shape? | §10 |

## Computational supplement

The script uses ball arithmetic to check four groups of finite inequalities for the Lennard–Jones potential and the repulsive comparison $r^{-12}$. Sections 8.5 and 9.1 state the tests. Appendices A and B describe the arithmetic and reproduction protocol.

| Check | What to inspect | Code |
| --- | --- | --- |
| C1 | Lattice sums, interpolation nodes and the rigidity margin | [Lines 60–150](certificate.py#L60-L150) |
| C2 | Inverse and solution residuals for the finite system | [Lines 246–378](certificate.py#L246-L378) |
| C3 | Bounds on the spectral correction and its derivatives | [Lines 177–245](certificate.py#L177-L245) |
| C4 | Midpoint, endpoint, interval and tail signs | [Midpoints](certificate.py#L153-L162) · [Sign tests](certificate.py#L379-L443) |

The [Python script](certificate.py) matches the SHA-256 digest in Appendix B. The repeat runs used CPython 3.12.14, python-flint 0.9.0 and FLINT 3.6.0. After normalizing line endings, all 156 lines of each run matched the corresponding archived log. Running the same code at two precisions checks numerical consistency. [320-bit log](certificate-320.txt) · [512-bit log](certificate-512.txt)

From this directory, use a fresh Python 3.12 environment and install the [pinned dependency](requirements.txt).

```sh
python -m pip install -r requirements.txt
python certificate.py 320
python certificate.py 512
```

Each successful run exits with status zero and ends with `PASS C1-C4 for LJ and R12`. When reporting a discrepancy, include the version line and the first failing check.

## Building the manuscript

The TeX source includes all figures and references. Run the following command three times from this directory to resolve all cross-references.

```sh
pdflatex -halt-on-error Crystallization_for_the_Planar_Lennard_Jones_Potential.tex
```

The [SHA-256 checksums](SHA256SUMS) identify the distributed manuscript, source, script, dependency file and reference logs. On Linux, run `sha256sum -c SHA256SUMS` on a fresh copy before rebuilding the PDF.
