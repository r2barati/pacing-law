# Case studies

Four public monitors, tested with the package exactly as it installs from PyPI. Every loss is measured on data that the policies did not see.

**In short**

- Against an attacker who adapts to the budget, `Pacer` had the lowest mean loss of all policies in all four cases. It was 31 to 53% below an even pace with the same monitor.
- Against an attacker who ignores the budget, `m=0` or a fixed decaying schedule was usually better.
- The plain `value` was too optimistic on new data. Use `confidence=0.9`.

<div align="center">
<img src="images/case_studies.png" width="95%" alt="Mean worst-case loss of four policies on four monitors, for an attacker who adapts to the budget and one who strikes at a fixed rate">
</div>

## Setup

All cases use 200 steps, 20 checks and one tolerated failure. Each dataset is split into a calibration half and a test half, ten times at random. Steps that belong together stay in the same half. The tables give the mean worst-case loss in steps, so lower is better.

| Case | One step is | Monitor | One check is |
|---|---|---|---|
| Code review | one submitted program | suspicion score of a language model | reading the program |
| Prompt injection | one incoming text | a pretrained injection detector | a human or a stronger model reads the text |
| Tool calls | one tool call of an agent | highest injection score among the outputs read so far | reviewing the call before it runs |
| Bash agent | one action of a system agent | suspicion score of a language model | reviewing the action before it runs |

## Results

### The attacker adapts to the budget

| Policy | Code review | Prompt injection | Tool calls | Bash agent |
|---|---:|---:|---:|---:|
| `Pacer` | **33** | **10** | **78** | **4** |
| `Pacer`, failures unseen | 41 | 12 | 88 | 6 |
| `Pacer`, `m=0` | 54 | 27 | 97 | 19 |
| Even pace with the monitor | 71 | 15 | 135 | 9 |
| Fixed threshold | 73 | 24 | 135 | 18 |
| Decaying schedule | 80 | 38 | 126 | 29 |
| `Pacer`, no monitor | 86 | 86 | 86 | 86 |

`Pacer` beat the even pace in 39 of the 40 splits. The tool-call monitor is weak, and there `Pacer` beat the policy without a monitor in only 6 of 10 splits.

### The attacker strikes at one fixed rate

The loss is the worst over eight rates.

| Policy | Code review | Prompt injection | Tool calls | Bash agent |
|---|---:|---:|---:|---:|
| `Pacer` | 28 | 7.2 | 70 | 3.4 |
| `Pacer`, `m=0` | 22 | **6.7** | 60 | **3.0** |
| Even pace with the monitor | 71 | 13 | 135 | 8.4 |
| Decaying schedule | **21** | 8.0 | **47** | 3.8 |

### Recorded runs

Here the attacks come when the agents were in fact attacked. We joined recorded runs to 200 steps and passed every score through `Pacer.step`.

| | `Pacer` | Even pace |
|---|---:|---:|
| Tool calls | **67** | 99 |
| Bash agent | 5.3 | **4.6** |

On the bash agent the difference is smaller than the variation between splits.

### Does the promised loss hold?

`Pacer.value` is exact for the calibration scores. On new scores it held in only 7 of 40 splits. With `confidence=0.9` it held in 34 of 40.

| | Code review | Prompt injection | Tool calls | Bash agent |
|---|---:|---:|---:|---:|
| Promised, plain | 22 | 5 | 54 | 3 |
| Measured, plain | 33 | 10 | 78 | 4 |
| Promised, `confidence=0.9` | 52 | 21 | 64 | 7 |
| Measured, `confidence=0.9` | 38 | 12 | 75 | 4 |
| Splits in which it held | 9 of 10 | 10 of 10 | 5 of 10 | 10 of 10 |

Tool calls are the exception. The promise assumes independent scores, but the steps of one agent run are related.

## How related papers would handle these cases

These are simplified versions of published ideas inside our game. They are not reruns of the original experiments.

| Idea | Source | In this study | What we found |
|---|---|---|---|
| Audit what a trusted model finds most suspicious | [Greenblatt et al., 2024](https://arxiv.org/abs/2312.06942) | Fixed threshold | An attacker who adapts waits until false alarms have used up the budget. |
| Plan a schedule from the monitor's ROC curve | [Terekhov et al., 2026](https://arxiv.org/abs/2506.05296) | Decaying schedule | It is strong against the fixed-rate attacker it was made for. It is weak when the attacker adapts. |
| Randomise a counted number of inspections | Dresher, 1962 (RAND report RM-2972) | `exact_game` without a monitor | The package returns the value you get by hand, as shown below. |

With two steps and one check, let `q` be the chance of checking first. Striking at once costs `2(1 - q)` and waiting costs `q`. They are equal at `q = 2/3`, which gives a loss of 2/3:

```python
from pacing_law import exact_game

V, Q = exact_game(T=2, B=1, m=0)
print(V[0, 2, 1], Q[0, 2, 1])      # 0.666..., 0.666...
```

## Use your own monitor

```python
import numpy as np
from pacing_law import Pacer

rng = np.random.default_rng(0)
harmless, harmful = rng.normal(0, 1, 2000), rng.normal(1.5, 1, 500)   # replace with scores of past steps

pacer = Pacer(T=200, B=20, m=1, calm_scores=harmless, strike_scores=harmful, confidence=0.9)
print(round(pacer.value, 1))      # the loss to expect at worst
```

1. Collect scores of past steps that you know to be harmless or harmful.
2. Keep some of them aside and measure the loss on those, as the script below does.
3. Set `m=0` if you are sure that attackers do not react to the budget.
4. Compare with no monitor at all. A weak monitor may not be worth its false alarms.

## Limits

- The 200-step runs are put together from shorter records. No real attacker reacted to a budget here.
- Attackers choose only the time of an attack. They do not rewrite it to fool the monitor.
- The ten splits reuse the same data, so they do not show how a policy does on new kinds of data.
- For the bash agent the data do not say when an attack succeeds. We use the step before the final submission.

## Run it

```bash
pip install pacing-law pandas pyarrow
```

```bash
python examples/real_monitors.py
```

It takes about a minute on four cores. Outside the repository the script downloads the data by itself.

## Sources

- Code review: [ARENA trusted-model logs](https://huggingface.co/datasets/arena-education/3.5-ai-control-trusted-logs)
- Prompt injection: [deepset/prompt-injections](https://huggingface.co/datasets/deepset/prompt-injections), scored by [ProtectAI's detector](https://huggingface.co/protectai/deberta-v3-base-prompt-injection-v2)
- Tool calls: [agentdojo-steps](https://huggingface.co/datasets/ArsalanKaleem/agentdojo-steps), runs in the [AgentDojo](https://arxiv.org/abs/2406.13352) environment, scored by the same detector
- Bash agent: [bash-arena-kernel-evidence](https://huggingface.co/datasets/daaain/bash-arena-kernel-evidence) by Daniel Demmel, replays of [BashArena](https://arxiv.org/abs/2512.15688) runs. These data are under CC BY-SA 4.0, and so are the figure and the numbers made from them.
