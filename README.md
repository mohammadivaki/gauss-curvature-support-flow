# Formalization of `doi:10.1016/j.jfa.2016.07.003`

> **Version formalized** · The [journal article](https://doi.org/10.1016/j.jfa.2016.07.003) (2016), pp. 2133–2165. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *Deforming a hypersurface by Gauss curvature and support function* by Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Deforming a hypersurface by Gauss curvature and support function*
- **Author** · Mohammad N. Ivaki
- **Source** · *Journal of Functional Analysis* **271** (2016), 2133–2165 · [DOI 10.1016/j.jfa.2016.07.003](https://doi.org/10.1016/j.jfa.2016.07.003)
- **Copyright** · © 2016 Elsevier Inc. All rights reserved.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization uses [unified-even-lp-minkowski](https://github.com/mohammadivaki/unified-even-lp-minkowski/tree/296a144d1abbf5ed486b035048927ce6ebc23e71) and its dependencies. The affine and regularity arguments draw on [curvature-image-iterations](https://github.com/mohammadivaki/curvature-image-iterations), [lp-curvature-stability](https://github.com/mohammadivaki/lp-curvature-stability) and [blaschke-santalo-plane](https://github.com/mohammadivaki/blaschke-santalo-plane). Additional sources and licenses are listed in [Vendor](Vendor/README.md).
- **Formalization license** · The project has no repository-wide license. Dependencies have their own licenses.

## Architecture

[GaussFlow.lean](GaussFlow.lean) imports the project. In the paper $n$ denotes the ambient dimension. In Lean `Ambient n` has dimension $n+1$.

- **Planar flows** · [Theorems A1–A3](GaussFlow/PlanarLimits.lean) use the curvature image in §8.1 and the estimates in §9. For $p=1$, Theorem 1.2 uses $\mathcal A_1^\varphi$ and uniqueness in the even class. As explained on p. 2136, the paper proves subsequential convergence in A2 for $p\lt 1$ and in A3. [The whole-family conclusions](GaussFlow/AndrewsTheorems.lean) on p. 2135 use the same subsequence and [an analytic gradient inequality](GaussFlow/Shooting.lean) for the planar equation.
- **Critical exponent** · [Theorems 1.1 and 1.3 and the endpoint in A1](GaussFlow/CriticalTheorems.lean) use [John’s lemma](GaussFlow/John.lean) and [Blaschke selection](GaussFlow/CriticalPosition.lean). [The critical equation](GaussFlow/Classification.lean) shows that the first limit is an ellipsoid. Near equality in the Blaschke–Santaló inequality yields the [smooth subsequence on p. 2157](GaussFlow/PinchingLimit.lean). [Linearization about ellipsoids](GaussFlow/NormalStability.lean) yields convergence of the whole family. [Polarity](GaussFlow/ContractNormal.lean) yields Theorem 1.3. The [alternative proofs](GaussFlow/DirectCritical.lean) use the [first subsequence directly](GaussFlow/RoundSmooth.lean).

## Source Correspondence

<details>
<summary>Statements and proofs</summary>

- **§1** · The [change of variables in the remark on p. 2135](GaussFlow/AndrewsCorrespondenceSphere.lean) relates the two planar equations. For convergence of the whole family, we apply the analytic gradient argument of [Andrews](https://math.jhu.edu/~js/Math745/andrews.pdf) to the support function. The [reduction](GaussFlow/Reduction.lean) uses the initial value and derivative of the support function.
- **§2** · [Theorem 2.1](GaussFlow/PolarRadii.lean) uses the first and second fundamental forms of the radial graph. [Lemma 2.3](GaussFlow/DualFlow.lean) yields (1.5) by polarity.
- **§3** · [Lemma 3.1](GaussFlow/EntropyPoint.lean), [entropy points](GaussFlow/EntropyBasic.lean) and [curvature images](GaussFlow/EntropyImage.lean). A [planar example](GaussFlow/BoundaryPoint.lean) illustrates Remark 3.4.
- **§4** · [Lemmas 4.1](GaussFlow/TsoPolar.lean) and [4.2](GaussFlow/TsoUpper.lean) use Tso’s argument. [Lemma 4.5](GaussFlow/Lemma45Closed.lean) bounds the [polar trace](GaussFlow/TraceEstimates.lean). [The lifetime estimates](GaussFlow/Lifetime.lean) use comparison with balls and the [cone argument](GaussFlow/Cone.lean).
- **§5** · The [first variation](GaussFlow/MonotoneVolume.lean), [Lemma 5.3](GaussFlow/Monotone.lean) and the [curvature-image argument](GaussFlow/CapMonotone.lean).
- **§6** · [Lemma 6.1](GaussFlow/EntropyDiameter.lean) uses the [three regions](GaussFlow/EntropyRegions.lean) of the sphere determined by John’s ellipsoid.
- **§7** · [Continuity](GaussFlow/EntropyContinuity.lean), [support bounds](GaussFlow/EntropyCorollary.lean), [Theorem 7.6](GaussFlow/EntropyPassage.lean) and [both limits in Lemma 7.8](GaussFlow/MonotoneSecond.lean).
- **§8** · [Fact 8.1, p. 2155](GaussFlow/HolderFact.lean). Let $g=f_K h_K^{1-p}\in C^{k,\alpha}$. In (1.3), $g=c/\varphi$. By the definitions on pp. 2133 and 2139, the origin lies in the interior of $K$ and $dS_K=f_K\thinspace d\sigma$. Since $h_K$ is Lipschitz and bounded away from zero, $f_K=g h_K^{p-1}\in C^{0,\alpha}$. The [interior estimates](GaussFlow/HolderInteriorRegularity.lean) yield $h_K\in C^{k+2,\alpha}$ with positive principal radii. By the [equivalence of the two formulations](GaussFlow/HolderBoundary.lean), $\partial K$ is of class $C^{k+2,\alpha}$ and the Gauss map is a $C^{k+1}$ diffeomorphism, as in the definition on p. 2139.
  - [The planar limit](GaussFlow/PlanarLimits.lean) uses [the curvature image in §8.1](https://github.com/mohammadivaki/unified-even-lp-minkowski/blob/296a144d1abbf5ed486b035048927ce6ebc23e71/UnifiedFlow/ImageSection.lean). In §8.2, [affine covariance](GaussFlow/Covariance.lean), the [Santaló point](GaussFlow/Centroid.lean) and the [first fixed point](GaussFlow/CriticalFamily.lean) yield the [limit of the volume product](GaussFlow/CriticalLimit.lean).
  - **P. 2157** · Following the argument of [27, §§3–5](https://arxiv.org/pdf/1304.6308#page=6) and [29, §6](https://arxiv.org/pdf/1312.4834#page=18), we apply a special linear transformation to place the body [between two concentric balls](GaussFlow/PinchingStability.lean) centered at the Santaló point. We use [the equality case](GaussFlow/PinchingEquality.lean) and compactness to obtain these bounds without assuming symmetry. [Harnack’s inequality](GaussFlow/Harnack.lean) and the [rescaled estimates](GaussFlow/PinchingIntervals.lean) yield [smooth convergence along a subsequence](GaussFlow/PinchingLimit.lean).
  - The linearized stability step cited in [34, Proposition 9.2.4] is proved for this flow using a [spectral estimate](GaussFlow/Linearized.lean) after projection onto the space of ellipsoids.
- **§9** · [Lemma 9.1](GaussFlow/PlanarMaterial.lean), [Lemma 9.2](GaussFlow/PlanarMotion.lean) and [Corollary 9.3](GaussFlow/PlanarCurvature.lean).
- **§10** · [Theorem 10.1](GaussFlow/Lutwak.lean), [Theorems 10.2 and 10.4 and Lemma 10.3](GaussFlow/CapTheorems.lean).

</details>

## Formalization Notes

### 1. Definition 3.3, p. 2141

In the weighted case the range is $-n\leq p\leq -n+1$. The point in the denominator is $e_p^\varphi$. The same superscript is missing in the weighted power integral in Definition 3.8.

### 2. After (3.2), p. 2142

For $p=1$ the curvature function of $\Lambda_1^\varphi K$ is $c/\varphi$. The curvature image is a ball only when $\varphi$ is constant.

### 3. Definition 3.8 and Lemma 5.3, pp. 2142 and 2147

For $p=0$ the weighted functional is invariant under dilations provided

$$
\int_{\mathbb S^{n-1}}\varphi^{-1}\thinspace d\sigma=n\omega_n.
$$

[Normalizing the weight](GaussFlow/Logarithmic.lean) changes only the time scale of the flow.

### 4. Lemma 5.3, pp. 2147–2148

The centering assumption is missing from the assertions on the monotonicity of $\mathcal{A}_p$ and $\mathcal{A}_p^{\varphi}$ in the first two parts. The proof uses $e_p(K_t)=0$ in the unweighted case and $e_p^{\varphi}(K_t)=0$ in the weighted case. By Lemma 5.1, it suffices to impose the corresponding condition at $t=0$, as in all applications.

### 5. Equation (5.1), p. 2148

For $p\gt 1$ the last inequality is reversed. The increasing quantity in Lemma 5.3 is $\log\mathcal B_p/(1-p)$.

### 6. Theorem 7.3, p. 2151

The functionals $\mathcal{A}_p$ and $\mathcal{A}_p^{\varphi}$ are real-valued (codomain $\mathbb R$, rather than $\mathbb R^n$ as in Theorem 7.1).

### 7. Theorem 7.6 and Lemma 7.7, p. 2153

In both mixed-volume displays in the proof of Theorem 7.6, include the common factor $n$ as in

$$
\int h_P\thinspace dS_K=nV_1(K,P).
$$

In the proof of Lemma 7.7, the product $V(K_t)\int h_{K_t}^{-n}\thinspace d\sigma$ is $\mathcal A_{-n}(K_t)$ by Definition 3.8.

### 8. Equation (8.2), p. 2156

With $c$ as in the stationary equation below (8.2), the [limit](GaussFlow/Normalization.lean) is $n\omega_n/c$. The numerator in the next formula for $c$ is $n\omega_n$, since

$$
\int h_L\thinspace dS_L=nV(L).
$$

### 9. Theorem 10.4, p. 2163

In [Lean](GaussFlow/CapStability.lean#L40) we follow the proof in the paper with two typographical corrections. In [Schneider’s inequality](GaussFlow/CapSchneider.lean#L48), the first term should be $(w/2)^2-1$ in place of $(w/2)^{1/2}-1$. The integrals over $[0,\pi/2]$ for the areas of the full disks are missing a factor of $2$.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks the source modules, proof dependencies and axioms, including the bundled libraries. For the critical case it also checks that the two proofs have identical statements and that only the proofs in [CriticalTheorems.lean](GaussFlow/CriticalTheorems.lean) use the near-equality estimate.

[Replay.lean](Replay.lean) rechecks the proofs in `GaussFlow`, `LpStability` and `Papers` in the Lean kernel over the external imports. The optional argument `--with-vendor` also replays the bundled PaperLib and TauCeti modules and requires considerably more memory.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import GaussFlow
open GaussFlow

#check theorem_A1
#check theorem_A2
#check theorem_A3
#check theorem_1_1
#check theorem_1_2
#check theorem_1_3

#print axioms theorem_A1
#print axioms theorem_A2
#print axioms theorem_A3
#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms theorem_1_3
```

</details>
