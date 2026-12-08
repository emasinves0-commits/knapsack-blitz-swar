# SWAR Field-Packed Exact Knapsack: weight-class prefix shifts, value-class prefix shifts, meet-in-the-middle

[![make.fun](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![rank](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/emasinves0-commits/knapsack-blitz-swar/rank.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![reward](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/emasinves0-commits/knapsack-blitz-swar/reward.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)

A make.fun entry for [0/1 Knapsack Blitz: Fastest Solver Wins](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313).

`main.py` (Python 3.13, standard library only, no network) reads the batch of 0/1 knapsack cases from the only file in `/input` and writes one exact maximum value per case to `/output/<id>.out`.

How it solves each case, chosen per case by a cost model over the four bounds the rules guarantee:

- Every usable item fits: the answer is the total value, found while filtering.
- Capacity DP packed into one Python big integer (SWAR fields): each field holds the best value for a capacity, one big-int shift-add-max step per item class. Items are grouped by weight and each class applies prefix shifts of its best values, so duplicate-heavy cases take sum over classes of min(count, W/w) steps instead of one step per item. Field width adapts to the total value, and weights are divided by their gcd when it exceeds 1.
- Value DP packed the same way: each field holds the least weight achieving a value, grouped by value with prefix shifts of the lightest weights; the answer is the highest field whose weight fits, read off with one packed comparison.
- Meet in the middle for few usable items, behind a branch-and-bound search with a fractional-knapsack upper bound and a node budget: random small cases close in a handful of nodes, and the budget hands hard cases to meet-in-the-middle, whose subset pairs of one half are Pareto-pruned and binary-searched against the other half.
- A Pareto-frontier DP stands behind the dispatch as an exact fallback for any case outside the stated bounds.

Every answer is the exact optimum; the solver is verified against brute force on small cases and a textbook DP on medium ones.
