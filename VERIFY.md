# How to check the result

The principal statements are in the namespace `Separation`. Read [the four-message theorem](lean/FourExample.lean) first. The definitions of the two channels are in [FourCodes](lean/FourCodes.lean).

| Claim | Lean entry point |
|---|---|
| Exact delivery and subset-channel prediction limits | [PredictionLimits](lean/PredictionLimits.lean) · `Prediction.prior_limit` and `Prediction.list_limit` |
| All competing channels and honest ratios | [PredictionSup](lean/PredictionSup.lean) · `Prediction.global_bounds` and [PriceRatio](lean/PriceRatio.lean) · `Prediction.upper` |
| List probabilities and gain | [RadicalMass](lean/RadicalMass.lean) · `Lists.triangular` and `Lists.gain_finite` |
| Equal profiles, lower example, converse | [SubsetProfile](lean/SubsetProfile.lean), [GainBounds](lean/GainBounds.lean) and [ListUpper](lean/ListUpper.lean) |
| Paired inequality and uniform simulation | [Geometric](lean/Geometric.lean) · `sharp` and [Order](lean/Order.lean) · `Tree.order_mixture` |
| Local information and causal normalization | [LocalPolicies](lean/LocalPolicies.lean), [HistoryLaw](lean/HistoryLaw.lean) and [Scheduled](lean/Scheduled.lean) · `Causal.probabilistic` |
| Products of call-wise comparisons | [TeamTransfer](lean/TeamTransfer.lean) · `Causal.transfer` |
| Optimal noiseless benchmark loss | [SingleLimit](lean/SingleLimit.lean) · `Prediction.single_limit` |

The Boolean flag `true` in the supremum definitions means both directions of profile domination. `false` permits all dominating competitors. The limit using `listMax` fixes the subset channel. The bounds using `globalMax` permit arbitrary numerator channels and leave a gap between coefficients. In the team model private signals may be represented by state labels, since each signal partitions the finite state space.

## Clean Lean verification

Install elan, Bash, Python 3.11 or later, Git and either `sha256sum` or `shasum`. The toolchain is Lean 4.33.1. The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

If you already have a matching environment, set `LEAN_PATH` to its built Mathlib and dependency directories and run `bash scripts/verify.sh --env` under that toolchain. This is the path used for the recorded check. It avoids downloading a second Mathlib. There is no need to build unrelated Lean projects.

[verify.sh](scripts/verify.sh) first verifies the [source checksums](evidence/lean.sha256). The [driver](scripts/audit.py) computes the local import order, compiles each module to a new temporary directory, treats warnings as errors, and checks the dependency reports printed by the source. It rejects proof holes and several unsafe shortcuts. A text scan is a consistency check. The proof checker is Lean. To save a comparable log in a pinned environment, run `lake env python3 -B scripts/audit.py > audit.log`.

The recorded run checks 107 modules and 427 dependency reports. The [saved log](evidence/lean.log) includes the version and all requested dependency reports. The permitted foundations are propositional extensionality, classical choice and quotient soundness. An axiom report does not by itself validate the interpretation of a definition, so read the statements linked above.

## Additional checks

The [example runner](scripts/examples.py) enumerates encoders and optimizes output decisions for the four-message matrices. It also checks a common partition, rational lower bounds and 1,568 seeded pairs of small matrices. The [subset script](scripts/list_example.py) computes identities over formal square-root coefficients for 2,046 codebooks. For larger gains it uses decimal arithmetic with extra precision. Their rounded values are illustrations. The limits and finite inequalities have separate proofs in Lean.

```sh
python3 -B scripts/examples.py | diff -u evidence/examples.log -
shasum -a 256 -c evidence/artifacts.sha256
```

Use `sha256sum --check` on systems with GNU coreutils. The [artifact manifest](evidence/artifacts.sha256) covers the ancillary files and the proof manifest. These hashes detect changes to the snapshot. They are unsigned. Check the original files before rebuilding the PDF.

## Paper

The [Markdown](paper/paper.md) includes the references and methodology. The [typesetter](paper/render.py) uses [metadata](metadata/results.json), Pandoc 3, TeX Live with pdfLaTeX, Palatino and Helvetica, and the pinned Python packages. PDF bytes can differ with system fonts and tool versions.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

The equal-cell construction in Lean uses residues modulo a factorial. The smaller interval refinement, the explanation of fixing independent random coins and the asymptotic consequence for bounded call counts are in the paper. Neither channel storage nor code optimization is asserted to be efficient. The earlier project and this extension are described in [AI_USE.md](AI_USE.md).
