import os
from math import gcd


def cap_dp(ws, vs, W, sumV):
    # SWAR field-packed DP over capacities: field c = best value with weight <= c.
    # Items grouped by weight; per class, prefix shifts take the k best values.
    g = 0
    for w in ws:
        g = gcd(g, w)
        if g == 1:
            break
    if g > 1:
        W //= g
        ws = [w // g for w in ws]
    groups = {}
    for w, v in zip(ws, vs):
        if w in groups:
            groups[w].append(v)
        else:
            groups[w] = [v]
    F = sumV.bit_length() + 2
    if F < 8:
        F = 8
    NF = W + 1
    FM = (1 << F) - 1
    MASK = (1 << (NF * F)) - 1
    REP = MASK // FM
    H = REP << (F - 1)
    Fm1 = F - 1
    dp = 0
    for w, lst in groups.items():
        lst.sort(reverse=True)
        K = W // w
        if K > len(lst):
            K = len(lst)
        sh = dp
        repk = REP
        pref = 0
        step = w * F
        base = dp
        for k in range(K):
            pref += lst[k]
            sh <<= step
            repk = (repk << step) & MASK
            cand = (sh + pref * repk) & MASK
            t = (base | H) - cand
            m = ((t & H) >> Fm1) * FM
            base = (base & m) | (cand & ~m)
        dp = base
    return (dp >> (W * F)) & FM


def val_dp(ws, vs, W, sumV, sumW):
    # SWAR field-packed DP over values: field x = least weight achieving value x.
    # Items grouped by value; per class, prefix shifts take the k lightest weights.
    g = 0
    for v in vs:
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
    INF = 1 << (sumW.bit_length() + 2)
    F = sumW.bit_length() + 5
    if F < 8:
        F = 8
    NF = S + 1
    FM = (1 << F) - 1
    MASK = (1 << (NF * F)) - 1
    REP = MASK // FM
    H = REP << (F - 1)
    Fm1 = F - 1
    dp = INF * REP - INF
    for v, lst in groups.items():
        lst.sort()
        K = S // v
        if K > len(lst):
            K = len(lst)
        sh = dp
        repk = REP
        pref = 0
        step = v * F
        base = dp
        for k in range(K):
            pref += lst[k]
            sh <<= step
            repk = (repk << step) & MASK
            cand = (sh + pref * repk + INF * (REP - repk)) & MASK
            t = (cand | H) - base
            m = ((t & H) >> Fm1) * FM
            base = (base & m) | (cand & ~m)
        dp = base
    ge = ((dp | H) - (W + 1) * REP) & H
    le = H ^ ge
    return ((le.bit_length() - 1) // F) * g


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
    lo_n = len(pws)
    for pw, pv in left:
        rem = W - pw
        lo = 0
        hi = lo_n
        while lo < hi:
            mid = (lo + hi) // 2
            if pws[mid] <= rem:
                lo = mid + 1
            else:
                hi = mid
        cand = pv + pvs[lo - 1]
        if cand > ans:
            ans = cand
    return ans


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
    # cost model in rough limb-op units
    best = None
    best_cost = None
    if W <= 2000000:
        # steps after weight grouping: sum min(cnt, W//w)
        cnt = {}
        for w in ws:
            cnt[w] = cnt.get(w, 0) + 1
        steps = 0
        for w, c in cnt.items():
            q = W // w
            steps += c if c < q else q
        F = sumV.bit_length() + 2
        cost = steps * (W * F // 30 + 8)
        best = 0
        best_cost = cost
    if sumV <= 2000000:
        cnt = {}
        for v in vs:
            cnt[v] = cnt.get(v, 0) + 1
        steps = 0
        for v, c in cnt.items():
            q = sumV // v
            steps += c if c < q else q
        F = sumW.bit_length() + 5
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
        return cap_dp(ws, vs, W, sumV)
    if best == 1:
        return val_dp(ws, vs, W, sumV, sumW)
    if best == 2:
        return mitm(ws, vs, W)
    # unreachable under the stated bounds; frontier DP stays exact and bounded
    return frontier_dp(ws, vs, W)


def main():
    names = os.listdir("/input")
    name = names[0]
    with open("/input/" + name, "rb") as f:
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
    os.makedirs("/output", exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    with open("/output/" + stem + ".out", "w") as f:
        f.write("\n".join(out) + "\n")


main()
