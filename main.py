import os
from bisect import bisect_right
from math import gcd

_CAP_CACHE = {}
_VAL_CACHE = {}


def cap_swar(ws, vs, W, sumV):
    if len(ws) <= 20:
        distinct = ws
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
    # Branch-and-bound with reduced-cost core fixing + U2 bound.
    # Items in exact efficiency order; the LP fill gives a break item k.
    # An item whose flip penalty (LP reduced cost) exceeds the LP gap
    # cannot flip in any solution beating the incumbent, so it is fixed;
    # only the unfixed core goes to DFS. Returns None on budget exhaust.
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
    br = bisect_right
    # Incumbent: greedy fill+refill, skip-break greedy, drop-refill.
    k = br(cumw, W, 0, n + 1) - 1
    best = cumv[k]
    rem = W - cumw[k]
    tot = best
    r = rem
    for i in range(k + 1, n):
        if sw[i] <= r:
            r -= sw[i]
            tot += sv[i]
    if tot > best:
        best = tot
    if k < n:
        tot = 0
        r = W
        for i in range(n):
            if i != k and sw[i] <= r:
                r -= sw[i]
                tot += sv[i]
        if tot > best:
            best = tot
        lo = k - 4
        if lo < 0:
            lo = 0
        for d in range(k - 1, lo - 1, -1):
            tot = cumv[d]
            r = W - cumw[d]
            for i in range(d + 1, n):
                if sw[i] <= r:
                    r -= sw[i]
                    tot += sv[i]
            if tot > best:
                best = tot
    mv = max(sv)
    if mv > best:
        best = mv
    if k >= n:
        return best
    # LP bound as exact fraction LPnum/sw[k]; gap = LP - best.
    wk = sw[k]
    vk = sv[k]
    lpnum = cumv[k] * wk + rem * vk
    if lpnum <= best * wk:
        return best
    # Fix items whose flip penalty >= gap (exact integer form):
    # taken i<k: penalty*wk = sv[i]*wk - sw[i]*vk ; fix in if
    #   lpnum - penalty*wk <= best*wk
    # untaken j>k: penalty*wk = sw[j]*vk - sv[j]*wk ; fix out likewise.
    gapw = lpnum - best * wk  # gap * wk, > 0
    fixed_w = 0
    fixed_v = 0
    cw = []
    cv = []
    acw = cw.append
    acv = cv.append
    for i in range(k):
        if sv[i] * wk - sw[i] * vk >= gapw:
            fixed_w += sw[i]
            fixed_v += sv[i]
        else:
            acw(sw[i])
            acv(sv[i])
    acw(wk)
    acv(vk)
    for j in range(k + 1, n):
        if sw[j] * vk - sv[j] * wk < gapw:
            acw(sw[j])
            acv(sv[j])
    cn = len(cw)
    if cn > 500 or (cn > 120 and cn * 10 > n * 9):
        return None
    cW = W - fixed_w
    # Core incumbent: greedy on core in efficiency order (core keeps the
    # global order), plus the global incumbent projected on the core.
    ccumw = [0] * (cn + 1)
    ccumv = [0] * (cn + 1)
    for i in range(cn):
        ccumw[i + 1] = ccumw[i] + cw[i]
        ccumv[i + 1] = ccumv[i] + cv[i]
    ck = br(ccumw, cW, 0, cn + 1) - 1
    cbest = ccumv[ck]
    r = cW - ccumw[ck]
    tot = cbest
    for i in range(ck + 1, cn):
        if cw[i] <= r:
            r -= cw[i]
            tot += cv[i]
    if tot > cbest:
        cbest = tot
    proj = best - fixed_v
    if proj > cbest:
        cbest = proj
    if ck >= cn:
        return fixed_v + cbest
    # Core root U2 bound.
    left = cW - ccumw[ck]
    t1 = 0
    if ck + 1 < cn:
        t1 = (cv[ck + 1] * left + cw[ck + 1] - 1) // cw[ck + 1]
    t2 = 0
    if ck > 0:
        t2 = cv[ck] - ((cw[ck] - left) * cv[ck - 1] + cw[ck - 1] - 1) // cw[ck - 1]
    if ccumv[ck] + (t1 if t1 > t2 else t2) <= cbest:
        return fixed_v + cbest
    stack = [(0, cW, 0)]
    pop = stack.pop
    app = stack.append
    nodes = 0
    while stack:
        i, rem, cur = pop()
        nodes += 1
        if nodes > budget:
            return None
        if i >= cn:
            if cur > cbest:
                cbest = cur
            continue
        kk = br(ccumw, ccumw[i] + rem, i, cn + 1) - 1
        bound = cur + ccumv[kk] - ccumv[i]
        if kk < cn:
            left = rem - (ccumw[kk] - ccumw[i])
            if left > 0:
                t1 = 0
                if kk + 1 < cn:
                    t1 = (cv[kk + 1] * left + cw[kk + 1] - 1) // cw[kk + 1]
                t2 = 0
                if kk > i:
                    t2 = cv[kk] - ((cw[kk] - left) * cv[kk - 1] + cw[kk - 1] - 1) // cw[kk - 1]
                bound += t1 if t1 > t2 else t2
        if bound <= cbest:
            continue
        app((i + 1, rem, cur))
        if cw[i] <= rem:
            app((i + 1, rem - cw[i], cur + cv[i]))
    return fixed_v + cbest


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
    cap_us = None
    val_us = None
    if W <= 2000000:
        cap_us = n * ((W + 1) * (sumV.bit_length() + 1) * 0.00030 + 0.35)
    if sumV <= 2000000:
        val_us = n * ((sumV + 1) * (sumW.bit_length() + 3) * 0.00030 + 0.35)
    if cap_us is None:
        sw_us = val_us
    elif val_us is None or cap_us <= val_us:
        sw_us = cap_us
    else:
        sw_us = val_us
    if n <= 600 or (sw_us is not None and sw_us > 6000 and W >= 300):
        if sw_us is None:
            budget = 20000 if n <= 36 else 12000
        elif sw_us < 60:
            budget = 0
        elif sw_us < 3000:
            budget = 2000
        else:
            budget = 12000
        if budget and n > 36 and val_us is not None and val_us <= (cap_us if cap_us is not None else val_us) and sumV < 5000:
            budget = 0
        if budget:
            ans = bb(ws, vs, W, budget)
            if ans is not None:
                return ans
    if sw_us is not None:
        if val_us is None or (cap_us is not None and cap_us <= val_us):
            return cap_swar(ws, vs, W, sumV)
        distinct_v = len(set(vs))
        dc_us = sumV * distinct_v * 1.2
        if dc_us < val_us * 0.6:
            return val_dc(ws, vs, W, sumV, sumW)
        return val_swar(ws, vs, W, sumV, sumW)
    if n <= 36:
        return mitm(ws, vs, W)
    return frontier_dp(ws, vs, W)


def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = os.listdir(indir)[0]
    with open(indir + "/" + name, "rb") as f:
        data = f.read()
    nums = list(map(int, data.split()))
    out = []
    if nums:
        i = 1
        ap = out.append
        for _ in range(nums[0]):
            N = nums[i]
            W = nums[i + 1]
            i += 2
            ws = []
            vs = []
            aw = ws.append
            av = vs.append
            sumW = 0
            sumV = 0
            for _ in range(N):
                w = nums[i]
                v = nums[i + 1]
                i += 2
                if w <= W:
                    sumW += w
                    sumV += v
                    if v:
                        aw(w)
                        av(v)
            if sumW <= W:
                ap(str(sumV))
            else:
                ap(str(solve_case(ws, vs, W, sum(ws), sumV)))
    try:
        os.makedirs(outdir)
    except FileExistsError:
        pass
    stem = name[:-3] if name.endswith(".in") else name
    fd = os.open(outdir + "/" + stem + ".out", os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
    os.write(fd, ("\n".join(out) + "\n").encode())
    os.close(fd)


main()
os._exit(0)
