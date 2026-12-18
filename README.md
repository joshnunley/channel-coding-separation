# Comparing finite channels by uniform message tests

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Text](paper/paper.md) · [Lean limits](lean/PredictionLimits.lean) · [Verification](VERIFY.md) · [Results](metadata/results.json) · [Citation](CITATION.cff)

**AI disclosure.** OpenAI Codex (GPT-6) contributed substantially to the mathematical research, proof development, formalization, examples and writing. See the [contributions and review record](AI_USE.md). Independent human verification and peer review are outstanding.

## What can uniform messages miss?

Two channels have identical optimal one-shot transmission probabilities for **every** number of equiprobable labels. For four labels with probabilities $(2,1,1,1)/5$, one gives $3/5$ and the other $1/2$. [Read the matrices](lean/FourCodes.lean), [check the theorem](lean/FourExample.lean) or run `python3 -B scripts/examples.py`.

Let $A_W(k)$ be $k$ times the best uniform success on channel $W$. Assume $A_W(k)\le A_V(k)$ for all $k$. Optimize encoders and decoders separately on each channel. The paper bounds how much $W$ can outperform $V$ on another task. The examples giving the lower bounds have identical profiles.

| Task | Worst ratio or estimate | Proof |
|---|---|---|
| Deliver one of at most $N$ messages under a new prior | Asymptotic to $\ln N/\ln\ln N$ | [Prior limit](lean/PredictionLimits.lean) |
| Predict a correlated target with a channel of width at most $N$ | Leading coefficient of $\ln N$ bounded below by $1/(2\sqrt\pi)$ and above by $1/2$ | [General bounds](lean/PredictionSup.lean) |
| Predict with the specified subset-reporting channel on $N$ inputs | Asymptotic to $\ln N/(2\sqrt\pi)$ | [Fixed-channel limit](lean/PredictionLimits.lean) |
| Compare one call with the credited noiseless benchmark | Asymptotic to $\tfrac12\ln N$ | [Benchmark limit](lean/SingleLimit.lean) |

Width means the smaller of the numerator channel's input and output sizes. The last row has a different denominator. It optimizes the noiseless reward multiplied by the uniform transmission probability at the chosen link size. The sharp coefficient for prediction over **all** channel pairs remains open.

## Where to start

* A [finite square-root recurrence](lean/RadicalMass.lean) computes the subset probabilities. The [product law](lean/SubsetLaw.lean) explains positivity and why $k$ distinct inputs give score $\sqrt k$. [Relabeling and covering](lean/ListPrice.lean) yield the converse.
* A [paired greedy estimate](lean/Geometric.lean) for two nonnegative matrices gives a logarithmic simulation loss. A [finite graph construction](lean/Sharpness.lean) shows sharpness for the benchmark.
* [Adaptive teams](lean/Scheduled.lean) have local information, histories and heterogeneous alphabets. [Tensor contraction](lean/TeamTransfer.lean) makes single-call comparison factors multiply.

```sh
lake exe cache get
bash scripts/verify.sh
python3 -B scripts/examples.py
```

The [clean build](evidence/lean.log) checks 107 modules and 427 dependency reports. The [small checks](evidence/examples.log) include exact coefficient identities for 2,046 codebooks. See the [verification guide](VERIFY.md) for pinned versions, formal scope and reproduction instructions.

## Version and review

[Version 0.1.0](https://github.com/joshnunley/channel-coding-separation/releases/tag/v0.1.0) includes the [paper](paper/paper.pdf), proofs and reproducibility files. See the [citation metadata](CITATION.cff) and [AI use and review record](AI_USE.md). No priority determination or peer review is claimed.
