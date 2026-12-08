import os

_CAP_CACHE = {}
_VAL_CACHE = {}


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def cap_dp(groups, W, sumV):
    # SWAR field-packed DP over capacities: field c = best value with weight <= c.
    # groups: weight -> values sorted descending. Per class, prefix shifts take
    # the k best values, so steps = sum over classes of min(count, W // w).
    g = 0
    for w in groups:
        g = _gcd(g, w)
        if g == 1:
            break
    if g > 1:
        W //= g
        groups = {w // g: lst for w, lst in groups.items()}
    F = sumV.bit_length() + 1
    if F < 8:
        F = 8
    key = (W, F)
    setup = _CAP_CACHE.get(key)
    if setup is None:
        NF = W + 1
        FM = (1 << F) - 1
        MASK = (1 << (NF * F)) - 1
        REP = MASK // FM
        setup = (MASK, REP, REP << (F - 1), FM)
        _CAP_CACHE[key] = setup
    MASK, REP, H, FM = setup
    Fm1 = F - 1
    dp = 0
    for w, lst in groups.items():
        K = W // w
        if K > len(lst):
            K = len(lst)
        step = w * F
        t = dp
        base = dp
        shift = 0
        for k in range(K):
            t += lst[k] * REP
            shift += step
            cand = (t << shift) & MASK
            m = (((base | H) - cand) & H) >> Fm1
            m *= FM
            base = cand ^ ((base ^ cand) & m)
        dp = base
    return (dp >> (W * F)) & FM


def val_dp(groups, W, sumV, sumW):
    # SWAR field-packed DP over values: field x = least weight achieving value x.
    # groups: value -> weights sorted ascending. Per class, prefix shifts take
    # the k lightest weights.
    g = 0
    for v in groups:
        g = _gcd(g, v)
        if g == 1:
            break
    S = sumV
    if g > 1:
        S //= g
        groups = {v // g: lst for v, lst in groups.items()}
    F = sumW.bit_length() + 3
    if F < 8:
        F = 8
    key = (S, F)
    setup = _VAL_CACHE.get(key)
    if setup is None:
        NF = S + 1
        FM = (1 << F) - 1
        MASK = (1 << (NF * F)) - 1
        REP = MASK // FM
        INF = 1 << (F - 2)
        setup = (MASK, REP, REP << (F - 1), FM, INF, INF * REP - INF, INF * REP)
        _VAL_CACHE[key] = setup
    MASK, REP, H, FM, INF, dp, INFREP = setup
    Fm1 = F - 1
    for v, lst in groups.items():
        K = S // v
        if K > len(lst):
            K = len(lst)
        step = v * F
        t = dp
        base = dp
        shift = 0
        lm = 0
        stepmask = (1 << step) - 1
        for k in range(K):
            t += lst[k] * REP
            shift += step
            lm = (lm << step) | stepmask
            cand = ((t << shift) & MASK) | (INFREP & lm)
            m = (((cand | H) - base) & H) >> Fm1
            m *= FM
            base = cand ^ ((base ^ cand) & m)
        dp = base
    Wc = W if W < sumW else sumW
    ge = ((dp | H) - (Wc + 1) * REP) & H
    le = H ^ ge
    return ((le.bit_length() - 1) // F) * g


def mitm(ws, vs, W):
    from bisect import bisect_right

    n = len(ws)
    h = n // 2
    pairs = [(0, 0)]
    for i in range(h, n):
        w = ws[i]
        v = vs[i]
        pairs += [(pw + w, pv + v) for pw, pv in pairs if pw + w <= W]
    pairs.sort()
    pws = []
    pvs = []
    best = -1
    for pw, pv in pairs:
        if pv > best:
            best = pv
            pws.append(pw)
            pvs.append(pv)
    left = [(0, 0)]
    for i in range(h):
        w = ws[i]
        v = vs[i]
        left += [(pw + w, pv + v) for pw, pv in left if pw + w <= W]
    ans = 0
    br = bisect_right
    for pw, pv in left:
        cand = pv + pvs[br(pws, W - pw) - 1]
        if cand > ans:
            ans = cand
    return ans


def branch_bound(ws, vs, W, budget=30000):
    # Exact DFS with fractional-knapsack upper bound; returns None when the
    # node budget runs out so the caller can fall back to meet-in-the-middle.
    from bisect import bisect_right

    order = sorted(range(len(ws)), key=lambda i: vs[i] / ws[i], reverse=True)
    sw = [ws[i] for i in order]
    sv = [vs[i] for i in order]
    n = len(sw)
    cumw = [0] * (n + 1)
    cumv = [0] * (n + 1)
    for i in range(n):
        cumw[i + 1] = cumw[i] + sw[i]
        cumv[i + 1] = cumv[i] + sv[i]
    # greedy incumbent
    best = 0
    rem = W
    tot = 0
    for i in range(n):
        if sw[i] <= rem:
            rem -= sw[i]
            tot += sv[i]
    best = tot
    for v in sv:
        if v > best:
            best = v
    br = bisect_right
    stack = [(0, W, 0)]
    nodes = 0
    while stack:
        i, rem, cur = stack.pop()
        nodes += 1
        if nodes > budget:
            return None
        if i >= n:
            if cur > best:
                best = cur
            continue
        # fractional bound over items i..n-1
        k = br(cumw, cumw[i] + rem, i, n + 1) - 1
        bound = cur + (cumv[k] - cumv[i])
        if k < n:
            left = rem - (cumw[k] - cumw[i])
            if left > 0:
                bound += (sv[k] * left + sw[k] - 1) // sw[k]
        if bound <= best:
            continue
        # exclude branch pushed first so include is explored first
        stack.append((i + 1, rem, cur))
        if sw[i] <= rem:
            stack.append((i + 1, rem - sw[i], cur + sv[i]))
    return best


def frontier_dp(ws, vs, W):
    # Pareto frontier of (weight, value) pairs no other pair beats; exact for
    # any case, used only as a safe fallback outside the stated bounds.
    fw = [0]
    fv = [0]
    for w, v in zip(ws, vs):
        nw = []
        nv = []
        i = 0
        j = 0
        nf = len(fw)
        bestv = -1
        while i < nf or j < nf:
            if j >= nf or (i < nf and fw[i] <= fw[j] + w):
                cw = fw[i]
                cv = fv[i]
                i += 1
            else:
                cw = fw[j] + w
                if cw > W:
                    j = nf
                    continue
                cv = fv[j] + v
                j += 1
            if cv > bestv:
                bestv = cv
                if nw and nw[-1] == cw:
                    nv[-1] = cv
                else:
                    nw.append(cw)
                    nv.append(cv)
        fw = nw
        fv = nv
    return fv[-1]


def solve_case(ws, vs, W, sumW, sumV):
    n = len(ws)
    if n == 0:
        return 0
    if sumW <= W:
        return sumV
    best = None
    best_cost = None
    wgroups = None
    vgroups = None
    if W <= 2000000 or sumV <= 2000000:
        wgroups = {}
        vgroups = {}
        for w, v in zip(ws, vs):
            if w in wgroups:
                wgroups[w].append(v)
            else:
                wgroups[w] = [v]
            if v in vgroups:
                vgroups[v].append(w)
            else:
                vgroups[v] = [w]
    if W <= 2000000:
        steps = 0
        for w, lst in wgroups.items():
            q = W // w
            steps += len(lst) if len(lst) < q else q
        F = sumV.bit_length() + 1
        best = 0
        best_cost = steps * (W * F // 30 + 8)
    if sumV <= 2000000:
        steps = 0
        for v, lst in vgroups.items():
            q = sumV // v
            steps += len(lst) if len(lst) < q else q
        F = sumW.bit_length() + 3
        cost = steps * (sumV * F // 30 + 8)
        if best_cost is None or cost < best_cost:
            best = 1
            best_cost = cost
    if n <= 36:
        cost = (1 << (n - n // 2)) * 60
        if best_cost is None or cost < best_cost:
            best = 2
            best_cost = cost
    if best == 0:
        for lst in wgroups.values():
            lst.sort(reverse=True)
        return cap_dp(wgroups, W, sumV)
    if best == 1:
        for lst in vgroups.values():
            lst.sort()
        return val_dp(vgroups, W, sumV, sumW)
    if best == 2:
        ans = branch_bound(ws, vs, W)
        if ans is None:
            ans = mitm(ws, vs, W)
        return ans
    # unreachable under the stated bounds; frontier DP stays exact and bounded
    return frontier_dp(ws, vs, W)


def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = os.listdir(indir)
    name = names[0]
    with open(indir + "/" + name, "rb") as f:
        data = f.read()
    nums = list(map(int, data.split()))
    out = []
    i = 1
    T = nums[0] if nums else 0
    for _ in range(T):
        N = nums[i]
        W = nums[i + 1]
        i += 2
        ws = []
        vs = []
        sumW = 0
        sumV = 0
        for _ in range(N):
            w = nums[i]
            v = nums[i + 1]
            i += 2
            if w <= W and v:
                ws.append(w)
                vs.append(v)
                sumW += w
                sumV += v
        out.append(str(solve_case(ws, vs, W, sumW, sumV)))
    os.makedirs(outdir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    with open(outdir + "/" + stem + ".out", "w") as f:
        f.write("\n".join(out) + "\n")


main()
