<div align="center">

<img src="docs/images/logo.png" width="130" alt="The Pacing Law">

# The Pacing Law

### Decide which steps of an AI agent to check when you can afford only a few checks and an attacker may wait you out

[![PyPI](https://img.shields.io/pypi/v/pacing-law.svg)](https://pypi.org/project/pacing-law/)
[![Tests](https://github.com/r2barati/pacing-law/actions/workflows/test.yml/badge.svg)](https://github.com/r2barati/pacing-law/actions/workflows/test.yml)
[![License](https://img.shields.io/badge/License-MIT-green.svg)](https://github.com/r2barati/pacing-law/blob/main/LICENSE)
[![Python](https://img.shields.io/badge/Python-3.10+-blue.svg)](https://github.com/r2barati/pacing-law/blob/main/pyproject.toml)
[![Proofs](https://img.shields.io/badge/Proofs-Lean%204-1a8f7a.svg)](https://github.com/r2barati/pacing-law/blob/main/lean/README.md)

<p align="center">
  <a href="#overview">Overview</a> ·
  <a href="#key-findings">Key Findings</a> ·
  <a href="#installation">Installation</a> ·
  <a href="#quick-start">Quick Start</a> ·
  <a href="#on-real-monitors">Case Studies</a> ·
  <a href="#what-to-rely-on">What to Rely On</a> ·
  <a href="#replicate-the-paper">Replication</a> ·
  <a href="#citation">Citation</a>
</p>

</div>

---

## Overview

An agent takes 200 actions. A cheap monitor scores each one, and a human can review 20. Reviewing whatever the monitor flags fails, because an attacker can wait until false alarms have used up the budget. `pacing_law` tells you at every step whether to spend a check now. The rule is built for the worst case: an attacker who knows how many checks you have left.

<div align="center">
<img src="docs/images/overview.png" width="62%" alt="One play of the game: the defender checks a step when its score passes a threshold that depends on the time and the checks left">
</div>

### What's included

| You want to | Use |
|---|---|
| Decide step by step whether to check | [`Pacer`](#in-an-agent-loop) |
| Know how many checks you need | [`checks_needed`](#how-many-checks-do-i-need) |
| Turn monitor scores into an ROC curve | `roc_from_scores`, `concave_roc` |
| Get values and check rates for every state | `exact_game`, `silent_game` |
| Score your own policy against the best attacker | `worst_case_loss` |
| Study the limit for long horizons | `law`, `silent_law` |

- **Code and data** of every experiment in the paper: [`experiments/`](https://github.com/r2barati/pacing-law/tree/main/experiments)
- **Machine-checked proofs** in Lean 4: [`lean/`](https://github.com/r2barati/pacing-law/blob/main/lean/README.md)
- **Guides**: [method](https://github.com/r2barati/pacing-law/blob/main/docs/METHOD.md), [case studies](https://github.com/r2barati/pacing-law/blob/main/docs/CASE_STUDIES.md) and [replication](https://github.com/r2barati/pacing-law/blob/main/docs/REPLICATION.md)

---

## Key Findings

<div align="center">
<img src="docs/images/agents.png" width="95%" alt="Loss of five policies on six agent settings against three kinds of attacker">
</div>

- **Check with higher probability as your tolerance for failures runs out.** Early failures cost more than late ones, so the best check rate depends on how many failures you can still absorb.
- **It helps against an attacker who adapts to the budget.** On twenty fresh splits the worst-case loss is 36 to 96% below that of uniform pacing with the same monitor. The reduction is only 16% for an attack type that the monitor was not calibrated on.
- **Simpler rules often win when the attacker does not adapt.** A rule that ignores the failure buffer then has a 6 to 23% lower loss.
- **Do not use the limit formula as a policy.** At 200 steps an attacker can wait it out, and it can lose to uniform pacing. `Pacer` uses the exact policy instead.

---

## Installation

```bash
pip install pacing-law
```

The only dependency is NumPy.

---

## Quick Start

### In an agent loop

```python
import numpy as np
from pacing_law import Pacer

# scores your monitor gave to past actions known to be harmless or harmful (higher = more suspicious)
rng = np.random.default_rng(0)
harmless, harmful = rng.normal(0, 1, 2000), rng.normal(1.5, 1, 500)

pacer = Pacer(T=200, B=20, m=1, calm_scores=harmless, strike_scores=harmful, noticed=False)

for score in rng.normal(0, 1, 200):      # your agent's actions, scored by the monitor
    if pacer.step(score):
        pass                             # hold this action for review

print(round(pacer.value, 1))             # worst-case expected loss, in steps
```

`m` is how many attacks may succeed before the damage is lasting. The loss is the number of steps left when that happens.

| Situation | Setting |
|---|---|
| You would notice a successful attack | `noticed=True` (the default), and call `pacer.record_failure()` when it happens |
| A successful attack could go unseen | `noticed=False`, as above |
| You have no monitor | leave out both score lists |

### How many checks do I need?

```python
from pacing_law import checks_needed, roc_from_scores

roc, _ = roc_from_scores(harmless, harmful)
print(checks_needed(T=200, max_loss=20, m=1, roc=roc))      # checks that keep the worst case at 20 steps or less
```

### More use cases

[`examples/use_cases.py`](https://github.com/r2barati/pacing-law/blob/main/examples/use_cases.py) answers six questions in one short script:

1. How many reviews do I need, with and without a monitor?
2. What does it cost if nobody notices a successful attack?
3. Which of several monitors is worth having?
4. How does the rule I use today do against the best attacker?
5. What changes if one check also protects the steps after it?
6. When should I make surprise visits if I have no monitor at all?

[`examples/agent_loop.py`](https://github.com/r2barati/pacing-law/blob/main/examples/agent_loop.py) shows the agent loop in full.

### How much does it help?

Worst-case expected loss in steps for the monitor above, with `T=200` and `m=1`. Lower is better.

| Checks | `Pacer`, failures noticed | `Pacer`, failures unseen | Uniform pace with the monitor | Check every alert (10% false alarms) |
|---:|---:|---:|---:|---:|
| 10 | **32** | 38 | 64 | 99 |
| 20 | **15** | 20 | 38 | 38 |
| 40 | **4** | 6 | 12 | 38 |

These are exact values from `worst_case_loss` for scores that follow the calibration data.

---

## On Real Monitors

We ran the package on four public monitors with 200 steps, 20 checks and one tolerated failure. The numbers are mean worst-case losses in steps on held-out data, against an attacker who adapts to the budget.

| Case | `Pacer` | Even pace | Fixed threshold | Decaying schedule |
|---|---:|---:|---:|---:|
| Code review | **33** | 71 | 73 | 80 |
| Prompt injection | **10** | 15 | 24 | 38 |
| Tool calls of an agent | **78** | 135 | 135 | 126 |
| Bash agent | **4** | 9 | 18 | 29 |

If the attacker ignores the budget, `m=0` or a decaying schedule is usually better. The [case studies](https://github.com/r2barati/pacing-law/blob/main/docs/CASE_STUDIES.md) show both situations, compare ideas from related papers and explain how to use your own monitor.

---

## What to Rely On

- **The worst case is exact for the calibration scores only.** On real detectors the true loss was often several times the plain `value`. Calibrate on recent data.
- **`confidence=0.9` allows for a small sample.** The value then holds with 90% probability if scores are independent. In the case studies it held in 34 of 40 splits, against 7 of 40 without it. It does not cover a new kind of attack that your monitor scores differently.
- **Use `m=0` if attackers surely do not react to your budget**, even if you can tolerate failures.
- **The loss must shrink with the time left.** If every failure costs the same whenever it happens, `Pacer` is the wrong tool.
- **The attacker must not see the score of the current action.** The guarantee does not cover that case.

The [method guide](https://github.com/r2barati/pacing-law/blob/main/docs/METHOD.md) explains the game, the quantities and the limits.

---

## Replicate the Paper

Everything runs on a CPU and needs no account or key. This rebuilds all tables and figures from the archived results in about a minute:

```bash
pip install -r requirements.txt
```

```bash
bash scripts/reproduce.sh tables
```

Without `tables` it reruns the main experiments first, which takes about 25 minutes on four cores. The [replication guide](https://github.com/r2barati/pacing-law/blob/main/docs/REPLICATION.md) lists which script makes what.

---

## Citation

```bibtex
@misc{barati2026pacing,
  title  = {The Pacing Law: Budgeted AI Control Under Adaptive Attack Timing},
  author = {Barati, Reza and Hu, Qinmin Vivian and Imani Aghdam, Sanam and Gharib, Aria},
  year   = {2026},
  note   = {Preprint}
}
```

## License

The code is under the MIT license. The data in `experiments/data` keep the licences of their sources, which are [listed there](https://github.com/r2barati/pacing-law/blob/main/experiments/data/README.md). The BashArena scores are CC BY-SA 4.0.
