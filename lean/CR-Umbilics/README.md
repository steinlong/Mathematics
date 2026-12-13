# Three Spheres without CR Umbilics

Lean 4 formalization of the polynomial construction in *Three Spheres without CR Umbilics* by Zhiwei Wang and Chenlong Yue.

## Main theorem

There exists a polynomial $S$ in four real variables with **integer coefficients** such that all five properties hold for the same $S$.

1. $S(0)<0$.
2. There exists $p\in\mathbb R^4$ with $S(p)=0$.
3. Every $v\in\mathbb R^4$ with $S(v)\leq 0$ satisfies $\lVert v\rVert^2\leq 1$.
4. For every $v,h\in\mathbb R^4$, the real Hessian satisfies $h^\mathsf{T}D^2S(v)h\geq 2\lVert h\rVert^2$.
5. The determinant $Q(S)$ is nonzero at every real point of $\{S=0\}$.

The Lean declaration is `CRSpheres.exists_integer_strongly_convex_cartan_level`. The four coordinates are the real and imaginary parts of $z$ and $w$ in that order. The geometric interpretation uses the Ebenfelt–Zaitsev criterion identifying the CR umbilical locus with the zero set of $Q$ on the hypersurface. That criterion, the diffeomorphism with the sphere and the $C^\infty$ approximation statement belong to the manuscript and are outside the scope of this formalization. [Main theorem](CRSpheres/IntegerExample.lean) · [Definition of the determinant](CRSpheres/Cartan.lean)

## Verify the proof

Install Git and the Lean toolchain manager Elan. Run the following commands from the root of the Mathematics repository. Elan selects Lean **4.33.1** from `lean-toolchain`. Lake uses the dependency commits recorded in `lake-manifest.json`. [Lean installation](https://lean-lang.org/install/) · [Pinned mathlib revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
cd lean/CR-Umbilics
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean ReadMain.lean
```

The cache command fetches precompiled mathlib dependencies. `lake build` compiles the proof library. `Verify.lean` prints the main theorem’s type and checks that its axiom dependencies are exactly `propext`, `Classical.choice` and `Quot.sound`. `ReadMain.lean` checks the Chinese restatement by applying the original theorem directly. Both checks also run in GitHub Actions. [Axiom check](Verify.lean) · [Chinese restatement](ReadMain.lean)

## Find a proof

| Step in the construction | Lean declaration | Source |
| --- | --- | --- |
| Equatorial identity | `equator` | [Equator](CRSpheres/Equator.lean) |
| The phase of the seed avoids a ray | `seedPhase_avoids_ray` | [SeedPhase](CRSpheres/SeedPhase.lean) |
| Nonvanishing on the two-sphere for all sufficiently large indices | `sphere_eventually_nonzero` | [SphereNonvanishing](CRSpheres/SphereNonvanishing.lean) |
| Iterated operators under Hopf pullback, for polynomials | `hopf_intertwines_iterates` | [Hopf](CRSpheres/Hopf.lean) |
| First variation of the determinant, for polynomial perturbations | `cartanQ_first_variation` | [CartanVariation](CRSpheres/CartanVariation.lean) |
| Nonvanishing on a perturbed compact level | `cartanQ_nonzero_on_compact_level` | [CartanEstimate](CRSpheres/CartanEstimate.lean) |
| Global Hessian bound for a rational polynomial | `exists_strongly_convex_rational_cartan_level` | [ConvexCorrection](CRSpheres/ConvexCorrection.lean) |
| Passage to integer coefficients | `exists_integer_strongly_convex_cartan_level` | [IntegerExample](CRSpheres/IntegerExample.lean) |

## 中文阅读入口

想先读懂命题，可以下载并解压仓库，在浏览器打开 **主定理对读.html**，逐项展开五个条件。想核对中文表述与 Lean 原文是否一致，可以在 GitHub 上打开 **ReadMain.lean**，找到 `theorem «中文主定理»`。从冒号到 `:=` 是命题，下一行直接引用了上面的整数系数主定理。在 Mathematics 仓库根目录运行上面的命令即可核验。[逐项对读页](主定理对读.html) · [中文 Lean 命题](ReadMain.lean)
