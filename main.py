import os

_CAP_CACHE = {}
_VAL_CACHE = {}


def cap_swar(ws, vs, W, sumV):
    # SWAR field-packed DP over capacities: field c = best value with weight <= c.
    # Field width F = bitlen(sumV)+1 keeps every field sum below 2**F (a field
    # holds a processed-items subtotal plus at most the current class prefix,
    # together at most sumV), so the guard bit at F-1 is free for the packed
    # compare: d = (dp|H)-cand has the guard bit set exactly where dp >= cand,
    # and cand + (d & sel) with sel the guard-expanded low mask is the max.
    from math import gcd

    if len(ws) <= 20:
        distinct = ws  # tiny case: per-item path, gcd cannot pay off
        g = 1
    else:
        distinct = set(ws)
        g = 0
        for w in distinct:
            g = gcd(g, w)
            if g == 1:
                break
        if g > 1:
            W //= g
            ws = [w // g for w in ws]
            distinct = set(ws)
    F = sumV.bit_length() + 1
    if F < 2:
        F = 2
    key = (W, F)
    setup = _CAP_CACHE.get(key)
    if setup is None:
        FM = (1 << F) - 1
        MASK = (1 << ((W + 1) * F)) - 1
        REP = MASK // FM
        setup = (MASK, REP, REP << (F - 1), FM)
        _CAP_CACHE[key] = setup
    MASK, REP, H, FM = setup
    Fm1 = F - 1
    dp = 0
    if len(distinct) * 2 < len(ws):
        # Weight-class prefix shifts: steps = sum over classes of
        # min(count, W // w), taking each class's best values first.
        groups = {}
        for w, v in zip(ws, vs):
            if w in groups:
                groups[w].append(v)
            else:
                groups[w] = [v]
        for w, lst in groups.items():
            lst.sort(reverse=True)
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
                d = (base | H) - cand
                e = d & H
                base = cand + (d & (e - (e >> Fm1)))
            dp = base
    else:
        for w, v in zip(ws, vs):
            cand = ((dp + v * REP) << (w * F)) & MASK
            d = (dp | H) - cand
            e = d & H
            dp = cand + (d & (e - (e >> Fm1)))
    return (dp >> (W * F)) & FM


def val_swar(ws, vs, W, sumV, sumW):
    # SWAR field-packed DP over values: field x = least weight achieving
    # value x (INF where unachieved). F = bitlen(sumW)+3 leaves room for
    # INF = 2**(F-2) plus any real weight below the guard bit. The packed
    # min is base - (d & sel) with d = (base|H)-cand.
    from math import gcd

    distinct = set(vs)
    g = 0
    for v in distinct:
        g = gcd(g, v)
        if g == 1:
            break
    S = sumV
    if g > 1:
        S //= g
        vs = [v // g for v in vs]
        distinct = set(vs)
    F = sumW.bit_length() + 3
    if F < 4:
        F = 4
    key = (S, F)
    setup = _VAL_CACHE.get(key)
    if setup is None:
        FM = (1 << F) - 1
        MASK = (1 << ((S + 1) * F)) - 1
        REP = MASK // FM
        INF = 1 << (F - 2)
        setup = (MASK, REP, REP << (F - 1), INF * REP - INF, INF * REP)
        _VAL_CACHE[key] = setup
    MASK, REP, H, dp, INFREP = setup
    Fm1 = F - 1
    if len(distinct) * 2 < len(vs):
        groups = {}
        for w, v in zip(ws, vs):
            if v in groups:
                groups[v].append(w)
            else:
                groups[v] = [w]
        for v, lst in groups.items():
            lst.sort()
            K = S // v
            if K > len(lst):
                K = len(lst)
            step = v * F
            stepmask = (1 << step) - 1
            t = dp
            base = dp
            shift = 0
            lm = 0
            for k in range(K):
                t += lst[k] * REP
                shift += step
                lm = (lm << step) | stepmask
                cand = ((t << shift) & MASK) | (INFREP & lm)
                d = (base | H) - cand
                e = d & H
                base = base - (d & (e - (e >> Fm1)))
            dp = base
    else:
        for w, v in zip(ws, vs):
            step = v * F
            cand = (((dp + w * REP) << step) & MASK) | (INFREP & ((1 << step) - 1))
            d = (dp | H) - cand
            e = d & H
            dp = dp - (d & (e - (e >> Fm1)))
    Wc = W if W < sumW else sumW
    ge = ((dp | H) - (Wc + 1) * REP) & H
    le = H ^ ge
    return ((le.bit_length() - 1) // F) * g


def val_dc(ws, vs, W, sumV, sumW):
    # Value DP by divide-and-conquer optimization. Per value class v with
    # weights sorted ascending, taking k items costs the prefix sum P[k];
    # P is convex, so the transition matrix dp[r+sv] + P[t-s] is Monge and
    # its argmin is monotone in t: each residue class r (mod v) is filled
    # in O((S/v) log) evaluations instead of one SWAR shift per item.
    from math import gcd

    g = 0
    for v in set(vs):
        g = gcd(g, v)
        if g == 1:
            break
    S = sumV
    if g > 1:
        S //= g
        vs = [v // g for v in vs]
    groups = {}
    for w, v in zip(ws, vs):
        if v in groups:
            groups[v].append(w)
        else:
            groups[v] = [w]
    INF = 10 ** 30
    dp = [INF] * (S + 1)
    dp[0] = 0
    for v, lst in groups.items():
        lst.sort()
        K = S // v
        if K > len(lst):
            K = len(lst)
        P = [0] * (K + 1)
        for k in range(K):
            P[k + 1] = P[k] + lst[k]
        ndp = dp[:]
        for r in range(v):
            tmax = (S - r) // v
            if tmax < 0:
                continue
            # D&C over t: ndp[r+tv] = min over s in [t-K, t] of dp[r+sv]+P[t-s]
            stack = [(0, tmax, 0, tmax)]
            while stack:
                tlo, thi, slo, shi = stack.pop()
                if tlo > thi:
                    continue
                t = (tlo + thi) // 2
                s0 = slo if slo > t - K else t - K
                s1 = shi if shi < t else t
                best = INF
                bs = s0
                base = r
                for s in range(s0, s1 + 1):
                    cand = dp[base + s * v] + P[t - s]
                    if cand < best:
                        best = cand
                        bs = s
                if best < ndp[base + t * v]:
                    ndp[base + t * v] = best
                stack.append((tlo, t - 1, slo, bs))
                stack.append((t + 1, thi, bs, shi))
        dp = ndp
    for x in range(S, -1, -1):
        if dp[x] <= W:
            return x * g
    return 0


def bb(ws, vs, W, budget):
    # Exact DFS branch-and-bound with a fractional-knapsack upper bound.
    # Items are ordered by efficiency with an exact adjacent-inversion fix
    # after the float sort, so the fractional fill is a true LP bound.
    # Returns None when the node budget runs out; the caller falls back.
    from bisect import bisect_right

    n = len(ws)
    ratios = [v / w for w, v in zip(ws, vs)]
    order = sorted(range(n), key=ratios.__getitem__, reverse=True)
    for _ in range(4):
        swapped = False
        for i in range(n - 1):
            a = order[i]
            b = order[i + 1]
            if vs[a] * ws[b] < vs[b] * ws[a]:
                order[i] = b
                order[i + 1] = a
                swapped = True
        if not swapped:
            break
    else:
        from functools import cmp_to_key

        order.sort(key=cmp_to_key(lambda a, b: vs[b] * ws[a] - vs[a] * ws[b]))
    sw = [ws[i] for i in order]
    sv = [vs[i] for i in order]
    cumw = [0] * (n + 1)
    cumv = [0] * (n + 1)
    for i in range(n):
        cumw[i + 1] = cumw[i] + sw[i]
        cumv[i + 1] = cumv[i] + sv[i]
    # Greedy incumbent, then a second greedy skipping the break item.
    best = 0
    rem = W
    tot = 0
    brk = -1
    for i in range(n):
        if sw[i] <= rem:
            rem -= sw[i]
            tot += sv[i]
        elif brk < 0:
            brk = i
    best = tot
    if brk >= 0:
        rem = W
        tot = 0
        for i in range(n):
            if i != brk and sw[i] <= rem:
                rem -= sw[i]
                tot += sv[i]
        if tot > best:
            best = tot
    mv = max(sv)
    if mv > best:
        best = mv
    br = bisect_right
    # Root bound: if the fractional fill cannot beat the incumbent, done.
    k = br(cumw, W, 0, n + 1) - 1
    bound = cumv[k]
    if k < n:
        left = W - cumw[k]
        if left > 0:
            bound += (sv[k] * left + sw[k] - 1) // sw[k]
    if bound <= best:
        return best
    stack = [(0, W, 0)]
    pop = stack.pop
    app = stack.append
    nodes = 0
    while stack:
        i, rem, cur = pop()
        nodes += 1
        if nodes > budget:
            return None
        if i >= n:
            if cur > best:
                best = cur
            continue
        k = br(cumw, cumw[i] + rem, i, n + 1) - 1
        bound = cur + cumv[k] - cumv[i]
        if k < n:
            left = rem - (cumw[k] - cumw[i])
            if left > 0:
                bound += (sv[k] * left + sw[k] - 1) // sw[k]
        if bound <= best:
            continue
        app((i + 1, rem, cur))
        if sw[i] <= rem:
            app((i + 1, rem - sw[i], cur + sv[i]))
    return best


def mitm(ws, vs, W):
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
    aw = pws.append
    av = pvs.append
    best = -1
    for pw, pv in pairs:
        if pv > best:
            best = pv
            aw(pw)
            av(pv)
    left = [(0, 0)]
    for i in range(h):
        w = ws[i]
        v = vs[i]
        left += [(pw + w, pv + v) for pw, pv in left if pw + w <= W]
    # Two-pointer sweep instead of a bisect per left subset: left sorted by
    # weight ascending makes W - pw descending, so the Pareto pointer only
    # moves down.
    left.sort()
    ans = 0
    j = len(pws) - 1
    for pw, pv in left:
        lim = W - pw
        while pws[j] > lim:
            j -= 1
        cand = pv + pvs[j]
        if cand > ans:
            ans = cand
    return ans


def frontier_dp(ws, vs, W):
    # Pareto frontier of (weight, value) pairs no other pair beats; exact
    # for any case, used only as a safe fallback outside the stated bounds.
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
    if n == 0 or sumV == 0:
        return 0
    if sumW <= W:
        return sumV
    # SWAR cost estimates (microsecond-scale units): steps ~ n, each step
    # ~10 big-int passes over (fields * F) bits.
    cap_us = None
    val_us = None
    if W <= 2000000:
        cap_us = n * ((W + 1) * (sumV.bit_length() + 1) * 0.00045 + 1.0)
    if sumV <= 2000000:
        val_us = n * ((sumV + 1) * (sumW.bit_length() + 3) * 0.00045 + 1.0)
    if cap_us is None:
        sw_us = val_us
    elif val_us is None or cap_us <= val_us:
        sw_us = cap_us
    else:
        sw_us = val_us
    # Branch-and-bound first where it can win: uncorrelated cases close in
    # a few hundred nodes, far under the SWAR cost; the node budget bounds
    # the waste on correlated cases before the SWAR fallback.
    if n <= 600:
        if sw_us is None:
            budget = 15000 if n <= 36 else 3000
        elif sw_us < 60:
            budget = 0
        elif sw_us < 3000:
            budget = 1200
        else:
            budget = 2500
        if budget and n > 36 and val_us is not None and val_us <= (cap_us if cap_us is not None else val_us) and sumV < 5000:
            # Coarse small-integer values: value ties make the fractional
            # bound prune almost nothing, so B&B explodes; value SWAR wins.
            budget = 0
        if budget and n > 36:
            # Strongly value-weight-correlated cases are subset-sum-like:
            # the fractional bound stays weak deep in the tree. Bail to
            # SWAR instead of burning the budget. (For n <= 36 B&B still
            # beats meet-in-the-middle on most correlated cases.)
            swv = sum(w * v for w, v in zip(ws, vs))
            sww = sum(w * w for w in ws)
            svv = sum(v * v for v in vs)
            sxy = n * swv - sumW * sumV
            if sxy > 0:
                sxx = n * sww - sumW * sumW
                syy = n * svv - sumV * sumV
                if sxx > 0 and syy > 0 and sxy * sxy * 100 > 72 * sxx * syy:
                    budget = 0
        if budget:
            ans = bb(ws, vs, W, budget)
            if ans is not None:
                return ans
    if sw_us is not None:
        if val_us is None or (cap_us is not None and cap_us <= val_us):
            return cap_swar(ws, vs, W, sumV)
        # Value DP: D&C optimization wins when there are few value classes
        # and many items per class (its cost grows with S * classes, the
        # SWAR cost with steps * S * F).
        distinct_v = len(set(vs))
        dc_us = sumV * distinct_v * 0.45
        if dc_us < val_us * 0.6:
            return val_dc(ws, vs, W, sumV, sumW)
        return val_swar(ws, vs, W, sumV, sumW)
    if n <= 36:
        return mitm(ws, vs, W)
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
    if nums:
        i = 1
        for _ in range(nums[0]):
            N = nums[i]
            W = nums[i + 1]
            seg = nums[i + 2:i + 2 + 2 * N]
            i += 2 + 2 * N
            ws_all = seg[0::2]
            if sum(ws_all) <= W:
                # Every item fits (weights are >= 1, so each is usable).
                out.append(str(sum(seg[1::2])))
                continue
            ws = []
            vs = []
            aw = ws.append
            av = vs.append
            for w, v in zip(ws_all, seg[1::2]):
                if w <= W and v:
                    aw(w)
                    av(v)
            out.append(str(solve_case(ws, vs, W, sum(ws), sum(vs))))
    os.makedirs(outdir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    with open(outdir + "/" + stem + ".out", "w") as f:
        f.write("\n".join(out) + "\n")


main()
