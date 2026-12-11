import os, sys

def solve_case(items, W):
    # items: list of (w, v) usable (w <= W), v > 0
    n = len(items)
    if n == 0 or W == 0:
        return 0
    tot_w = 0
    tot_v = 0
    for w, v in items:
        tot_w += w
        tot_v += v
    if tot_w <= W:
        return tot_v
    cap_cost = n * W
    val_cost = n * tot_v
    if n <= 30 and (cap_cost > 2000000 and val_cost > 2000000 or n <= 26):
        return _mitm(items, W)
    if cap_cost <= val_cost and cap_cost <= 2400000:
        return _dp_cap(items, W)
    if val_cost <= 2400000:
        return _dp_val(items, W, tot_v)
    return _bnb(items, W)

def _dp_cap(items, W):
    # SWAR field-packed DP over capacities when values fit fields;
    # falls back to plain list DP with monotone slicing.
    maxv = 0
    for w, v in items:
        if v > maxv:
            maxv = v
    tot_v = 0
    for w, v in items:
        tot_v += v
    bits = tot_v.bit_length() + 1
    if bits <= 60 and W <= 200000:
        return _swar(items, W, bits)
    dp = [0] * (W + 1)
    for w, v in items:
        # slice update via local references for speed
        prev = dp
        dp = prev[:w] + [a if a >= b + v else b + v for a, b in zip(prev[w:], prev)]
    return dp[W]

def _swar(items, W, bits):
    mask = (1 << bits) - 1
    guard = 1 << (bits - 1)
    # pack dp[c] into field c of a big int, each field `bits` wide
    packed = 0
    ones = _ones(W, bits)
    guards = ones << (bits - 1)
    full = _full(W, bits)
    for w, v in items:
        shifted = (packed << (w * bits)) + v * ones
        # fields below w have no source: zero them so they cannot win the max
        shifted &= full ^ ((1 << (w * bits)) - 1)
        shifted &= full
        # fieldwise max: guard-bit subtraction marks fields where packed >= shifted
        diff = (packed | guards) - shifted
        ge = diff & guards
        sel = (ge >> (bits - 1)) * mask
        packed = (packed & sel) | (shifted & ~sel)
        packed &= full
    return (packed >> (W * bits)) & mask

_ONES = {}
def _ones(W, bits):
    key = (W, bits)
    r = _ONES.get(key)
    if r is None:
        r = ((1 << (bits * (W + 1))) - 1) // ((1 << bits) - 1)
        _ONES[key] = r
    return r

def _guards(W, bits):
    return _ones(W, bits) << (bits - 1)

def _full(W, bits):
    return (1 << (bits * (W + 1))) - 1

def _dp_val(items, W, tot_v):
    INF = tot_v * 0 + 10 ** 30
    dp = [INF] * (tot_v + 1)
    dp[0] = 0
    cur = 0
    for w, v in items:
        hi = cur
        for x in range(hi, -1, -1):
            nv = dp[x] + w
            if nv < dp[x + v]:
                dp[x + v] = nv
        cur += v
    ans = 0
    for x in range(tot_v + 1):
        if dp[x] <= W:
            ans = x
    return ans

def _mitm(items, W):
    n = len(items)
    h = n // 2
    left = items[:h]
    right = items[h:]
    def enum(part):
        res = [(0, 0)]
        for w, v in part:
            res += [(a + w, b + v) for a, b in res if a + w <= W]
        return res
    A = enum(left)
    B = enum(right)
    B.sort()
    # prune B to Pareto frontier (weight asc, value strictly increasing)
    front = []
    best = -1
    for w, v in B:
        if v > best:
            front.append((w, v))
            best = v
    import bisect
    fw = [w for w, v in front]
    ans = 0
    for w, v in A:
        i = bisect.bisect_right(fw, W - w) - 1
        cand = v + (front[i][1] if i >= 0 else 0)
        if cand > ans:
            ans = cand
    return ans

def _bnb(items, W):
    # sort by efficiency desc (exact integer compare via cross multiply on sort key float is
    # unsafe for ties at 1e12 scale; use Fraction-free key: sort by v/w as float then fix
    # adjacent inversions with exact compare)
    it = sorted(items, key=lambda p: -(p[1] / p[0]))
    n = len(it)
    ws = [p[0] for p in it]
    vs = [p[1] for p in it]
    # incumbent: greedy + skip-break + drop-refill
    def greedy(order_skip=-1):
        cap = W
        val = 0
        taken = []
        for i in range(n):
            if i == order_skip:
                continue
            if ws[i] <= cap:
                cap -= ws[i]
                val += vs[i]
                taken.append(i)
        return val, taken
    best, taken = greedy()
    # drop-refill: drop each of last 4 taken, refill
    for d in taken[-4:]:
        cap = W
        val = 0
        for i in range(n):
            if i == d:
                continue
            if ws[i] <= cap:
                cap -= ws[i]
                val += vs[i]
        if val > best:
            best = val
    # LP relaxation (fractional) exact: returns (num, den) bound value as float-free pair
    # core-fixing with reduced costs
    # prefix sums for LP bound at any node handled inside DFS via suffix fractional fill
    # fractional fill from index i with capacity cap: exact via integer arithmetic
    def frac_bound(i, cap, val):
        # returns upper bound * ws[brk] scaled to avoid floats: we compare with best*ws[brk]
        j = i
        while j < n and ws[j] <= cap:
            cap -= ws[j]
            val += vs[j]
            j += 1
        if j < n:
            return val, j, cap
        return val, -1, cap
    # core fixing: compute LP solution; items before break with reduced cost >= gap fixed in,
    # after break fixed out
    lp_val, brk, rem = frac_bound(0, W, 0)
    if brk < 0:
        return lp_val
    # LP optimum value = lp_val + vs[brk]*rem/ws[brk]; gap = LP - best (scaled by ws[brk])
    gap_scaled = (lp_val - best) * ws[brk] + vs[brk] * rem
    if gap_scaled <= 0:
        return best
    fixed_in_val = 0
    fixed_in_w = 0
    core = []
    for i in range(n):
        if i < brk:
            # penalty for dropping i: vs[i] - ws[i]*vs[brk]/ws[brk]
            pen = vs[i] * ws[brk] - ws[i] * vs[brk]
            if pen >= gap_scaled:
                fixed_in_val += vs[i]
                fixed_in_w += ws[i]
            else:
                core.append(i)
        elif i == brk:
            core.append(i)
        else:
            pen = ws[i] * vs[brk] - vs[i] * ws[brk]
            if pen < gap_scaled:
                core.append(i)
    if len(core) > 120 and len(core) > 0.9 * n:
        return _dp_cap(items, W) if n * W <= 4000000 else _dp_val(items, W, sum(vs))
    cw = [ws[i] for i in core]
    cv = [vs[i] for i in core]
    cn = len(core)
    cap0 = W - fixed_in_w
    # suffix fractional bounds precomputed as (full_val, break_idx, rem) not trivial with
    # varying cap; DFS with U2 bound computed per node
    sys.setrecursionlimit(100000)
    nodes = [0]
    budget = 4000000
    def dfs(i, cap, val):
        nonlocal best
        nodes[0] += 1
        if nodes[0] > budget:
            return
        if val > best:
            best = val
        if i >= cn:
            return
        # U2 bound: fractional fill from i
        j = i
        c = cap
        ub = val
        while j < cn and cw[j] <= c:
            c -= cw[j]
            ub += cv[j]
            j += 1
        if j < cn:
            # U2: price fraction of break item at next item's ratio (or drop last taken frac)
            if j + 1 < cn:
                # ub + c * cv[j+1]/cw[j+1]
                if (ub - best) * cw[j + 1] + c * cv[j + 1] <= 0:
                    return
            else:
                if (ub - best) * cw[j] + c * cv[j] <= 0:
                    return
        else:
            if ub <= best:
                return
        if cw[i] <= cap:
            dfs(i + 1, cap - cw[i], val + cv[i])
        dfs(i + 1, cap, val)
    dfs(0, cap0, fixed_in_val)
    return best

def main():
    idir = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    odir = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    inp = os.listdir(idir)[0]
    data = open(idir + '/' + inp, 'rb').read()
    nums = list(map(int, data.split()))
    out = []
    pos = 0
    if not nums:
        ans = b''
    else:
        T = nums[0]
        pos = 1
        for _ in range(T):
            N = nums[pos]; W = nums[pos + 1]; pos += 2
            items = []
            for k in range(N):
                w = nums[pos]; v = nums[pos + 1]; pos += 2
                if w <= W and v > 0:
                    items.append((w, v))
            out.append(str(solve_case(items, W)))
        ans = ('\n'.join(out) + '\n').encode() if out else b''
    os.makedirs(odir, exist_ok=True)
    fd = os.open(odir + '/' + inp[:-3] + '.out', os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(fd, ans)
    os.close(fd)
    os._exit(0)

main()
