# Branch-and-Bound First, SWAR Field-Packed Exact Knapsack: fractional bound with node budget, packed capacity/value DP, meet-in-the-middle

[![make.fun](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![rank](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/emasinves0-commits/knapsack-blitz-swar/rank.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)
[![reward](https://make.fun/badge/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313/emasinves0-commits/knapsack-blitz-swar/reward.svg)](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313)

A make.fun entry for [0/1 Knapsack Blitz: Fastest Solver Wins](https://make.fun/bounty/u-hamsyh-0-1-knapsack-blitz-fastest-solver-wins-ccf0b313).

`main.py` (Python 3.13, standard library only, no network) reads the batch of 0/1 knapsack cases from the only file in `/input` and writes one exact maximum value per case to `/output/<id>.out`.

How it solves each case, chosen per case by a cost model over the four bounds the rules guarantee:

- Every usable item fits: the answer is the total value, detected from the parsed sums before any filtering loop.
- Branch-and-bound first where it can win: items ordered by efficiency (float sort repaired by exact cross-multiplication so the fractional fill is a true LP upper bound), a greedy incumbent plus a break-item-skipping second greedy, a root-bound early exit, and a node budget sized against the SWAR cost estimate. Uncorrelated cases close in a few hundred nodes. Two predictors keep the budget from being burned where B&B is weak: strongly value-weight-correlated cases (subset-sum-like) and coarse small-integer values (value ties defeat pruning) go straight to the packed DP.
- Capacity DP packed into one Python big integer (SWAR fields): each field holds the best value for a capacity. The packed max is one subtraction trick (`cand + (d & sel)` from the guard bits of `(dp|H)-cand`), seven big-int passes per step. Duplicate-heavy cases group items by weight and apply prefix shifts of each class's best values, so steps are sum over classes of min(count, W/w) instead of one step per item; distinct-heavy cases step per item and skip the grouping overhead. Field width adapts to the total value, and weights are divided by their gcd when it exceeds 1.
- Value DP, two ways chosen by cost: packed SWAR fields holding the least weight achieving each value (grouped by value with prefix shifts of the lightest weights, answer read off with one packed comparison), or — when there are few value classes and many items per class — divide-and-conquer optimization over the value classes: taking k items of one value costs the prefix sum of its k lightest weights, that prefix sequence is convex, so the transition matrix is Monge and each residue class fills in O((S/v) log) evaluations instead of one packed shift per item.
- Meet in the middle for few usable items when the packed DPs are infeasible: subset pairs of one half are Pareto-pruned, and the other half is swept against them with a two-pointer scan instead of a binary search per subset.
- A Pareto-frontier DP stands behind the dispatch as an exact fallback for any case outside the stated bounds.

Every answer is the exact optimum; the solver is verified against brute force on 1,200+ small cases (each method forced separately), a textbook DP on medium cases, near-equal-ratio stress cases, and a hidden-test-shaped suite checked against an independent reference.
