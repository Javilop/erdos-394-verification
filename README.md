# Erdős 394 · Both summatory questions

**Yes to both questions.** Let $t_k(n)$ be the least **positive** starting value of a length-$k$ consecutive product divisible by $n$. Write $T_k(x)=\sum_{1\le n\le x} t_k(n)$. Star Fleet Math proves

$$
T_2(x)=O\!\left(\frac{x^2}{(\log x)^{1/2048}}\right),
\qquad T_{k+1}(x)=o(T_k(x))\quad\text{for each fixed } k\ge 2.
$$

[Colin Snyder, Star Fleet Math](https://starfleetmath.com/) is credited for the proofs and Lean formalizations in [the source registry](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/proofs.yaml#L692-L716). [Will Blair's mirror](https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-394) hosts the cited project and records an earlier independent check. This repository fetches that snapshot on demand and adds a statement comparison and a quantitative corollary. No priority claim is made.

[Erdős Problem a Day, 25 July](https://erdosproblemaday.com/day/489-394-starfleet-independent-verification) reported its own independent build of Snyder's proofs of 394 and 489. The additional steps here include the comparison for natural and real cutoffs and the quantitative bound for several successive ratios.

## Which statements are checked?

[Formal Conjectures, problem 394](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/394.lean) gives two main targets. The [EPAD summary](https://erdosproblemaday.com/problem/394) displays the first. [Review394.lean](Review394.lean) reproduces the catalogue's minimum and both targets under a new namespace. The equality of the minima and the equality of the real-cutoff sums hold by definition.

* **Part I.** The source proves a real-cutoff bound. The catalogue's [Vinogradov notation](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean#L25) explicitly gives both functions domain $\mathbb N$. We check the notation itself and restrict the real theorem along $n\mapsto(n:\mathbb R)$, which tends to infinity. The explicit witness $1/2048$ comes from [FirstQuestion.lean](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-394/Research/FirstQuestion.lean).
* **Part II.** Both sides use real cutoffs, with the sum through the inclusive natural floor. The [all-cutoff little-o theorem](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-394/Research/DenseHierarchyLittleO.lean) directly supplies the catalogue proposition, including $k=2$.

## Additional estimate

For $X=\lfloor x\rfloor$, put $N=\lfloor\log_{16} X\rfloor$ and $H(x)=\lfloor\log_2 N\rfloor$ at sufficiently large $x$. The [Star Fleet Math comparison](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-394/Research/DenseHierarchyComparison.lean#L28-L34) holds at **every** integer $X$ between $16^N$ and $16^{N+1}$. Thus `adjacent` gives $H(x)T_{k+1}(x)\le 3T_k(x)$ eventually. Keeping this factor at each step, `fixed_steps` proves

$$
H(x)^d T_{k+d}(x) \le 3^d T_k(x)
$$

for fixed integers $k\ge2$ and $d\ge0$, once $x$ is sufficiently large depending on them. Combining this at $k=2$ with the authors' explicit first estimate, `combined` gives

$$
H(x)^d T_{2+d}(x) \le 7680\cdot 3^d x^2\exp\!\left(-\frac{\log\log x}{2048}\right).
$$

The induction intersects finitely many eventual estimates. The threshold may depend on $d$, so the argument makes no assertion for a step count growing with $x$.

## Other results under the same problem number

Erdős and Hall's 1978 upper bound, cited in the catalogue, already implies $T_2(x)=o(x^2)$. Their stronger proposed little-o assertion for **every** $c<\log 2$ is a separate variant. [Mira Leung's PALOMAR record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000005&version=1) gives a disproof using $c=2/3$. It is consistent with the much smaller exponent above.

The three recent EPAD reviews concern the **factorial-gap variant**, which asks for infinitely many $n$ satisfying $t_k(n!)<t_{k-1}(n!)-1$ simultaneously for $2\le k<n$.

* [Nicolas Fernando Martini, 22 December 2026](https://erdosproblemaday.com/submission/855b6v) treats the small cases through 17 and revisits the classical $n=10$ example of Erdős, Graham and Selfridge.
* [Bitmatico, 23 December](https://erdosproblemaday.com/submission/aazetw) reports a classification for $3\le n\le120$, including $43$.
* [Bitmatico, 24 December](https://erdosproblemaday.com/submission/xtf2d3) proves simultaneous control near the top of the range of $k$ along infinite families and reports further finite failure witnesses.

EPAD marks these as verified partial contributions, with the scope of its computational checks detailed in each review. This replay concerns the summatory questions only. It leaves factorial-gap infinitude untouched.

## Reproduce

Use Git, Python 3.11 or later and Lean 4.31.0. The [workflow](.github/workflows/check.yml) includes the Linux release checksum.

1. `python3 -B -u verify.py --sources-only` checks the [pinned revisions](project.json), [114 file digests](sources.sha256), both catalogue files, the upstream inputs and [four source mutations](comparison.py). It screens all 107 Lean files in the project.
2. `python3 -B -u verify.py` also retrieves the locked dependencies and mathlib cache, builds `Research.Basic` and its imports, and compiles the review with warnings as errors. Three controls change $c>0$ to $c>1$, $k\ge 2$ to $k\ge 1$, and $3^d$ to $2^d$. The same proofs must fail at the altered types and succeed after restoration. These tests check the types only.
3. The full command checks 12 axiom reports, rejects an isolated proof hole, and runs `leanchecker --fresh -v Review394`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The catalogue statements, definition and notation are credited to the Formal Conjectures Authors and used under [Apache-2.0](LICENSE-Apache-2.0). The [mirror's license](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/LICENSE) is included in the hash checks.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
