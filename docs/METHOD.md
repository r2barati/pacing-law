# Method

## The game

A run has `T` steps. The defender can check at most `B` of them. At each step a monitor gives a score, and the defender decides whether to check. An attacker picks the steps at which to strike. The attacker sees the time and the checks left but not the current score.

- A checked strike is caught and ends the attack.
- An unchecked strike uses up one tolerated failure. There are `m` of them.
- The strike after the last tolerated failure is final. It costs the number of steps left.

One check can protect several steps in a row (`d` in `exact_game`). The monitor enters through its ROC curve: the share of harmful steps it catches at each rate of false checks.

## The exact policy

Backward recursion over the steps left, the checks left and the failures left gives the smallest worst-case loss. It also gives the best check rate in every state. `Pacer` and `exact_game` use this recursion. At each step `Pacer` turns the rate into a score threshold. If two rates give the same value up to `1e-13`, the smaller one is used. Setup time and memory grow with `T * B * (m + 1)` and take well under a second for 200 steps and 20 checks.

With `noticed=False` the defender is never told about a successful strike. `Pacer` then uses a policy that never reads the failure count. Its `value` is still its exact worst case, but for `m >= 1` a better policy may exist.

## The law

For long runs the smallest loss approaches `T * phi_m(B / T)`, where `phi_m` solves one ordinary differential equation. `law` computes it and `silent_law` does the same for unseen failures. The law is a lower bound for every finite run. It explains why the check rate should rise as failures are used up. It should not be used as a policy at a few hundred steps, because an attacker can wait until its budget is gone.

## Calibration

`roc_from_scores` builds the ROC curve from past scores and takes its concave hull. With `confidence=` it lowers the curve so that the promised value holds with that probability over the calibration sample. New scores must come from the same distributions.

## What is not covered

- Losses that do not shrink with the time left
- Attackers who also choose what to submit in order to fool the monitor
- Checks that miss a strike, in the package (`experiments/general_game.py` studies them)
- An unknown number of steps
- Scores that depend on earlier scores
