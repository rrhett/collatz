#!/usr/bin/env python3
"""
Standalone verification of the external analytic cutoffs (Rhin 1987 and
Barina's x_min >= 2^71 + continued-fraction convergent q_37) passed as
hypotheses into the Lean 4 cycle-elimination theorems:

  - CycleBounds.lean:      no_h1_cycle_of_baker_bound      (h = 1  => M <= 283)
  - H2Cycles.lean:         no_h2_cycle_of_baker_bound      (h = 2  => M <= 859)
  - GeneralHCycles.lean:   no_h3_cycle_of_baker_bound      (h = 3  => M <= 1928)
  - GeneralHCycles.lean:   no_cycle_h_le_75_of_barina_rhin (h <= 75, M_max < q_37)
  - HercherBootstrap.lean: no_cycle_h_le_88_of_barina_rhin (h <= 88, 8-round CF bootstrap)

Uses only the Python standard library (decimal, math).
"""

import decimal
import math

decimal.getcontext().prec = 150

LN2 = decimal.Decimal(2).ln()
LN3 = decimal.Decimal(3).ln()
LOG2_3 = LN3 / LN2
RHIN_EXP = decimal.Decimal("13.3")


def rhin_lower(A: int) -> decimal.Decimal:
    """Rhin (1987) effective lower bound: |A ln 2 - M ln 3| > A^(-13.3)."""
    return decimal.Decimal(A) ** (-RHIN_EXP)


def verify_h1_rhin() -> int:
    """For h = 1: 2^(2M - n - 1) < 3^(M - 1) and 2^(n - 1)(2^A - 3^M) < 2^A."""
    max_M = 0
    for M in range(2, 1000):
        p3m1 = 3 ** (M - 1)
        min_n = max(2, 2 * M - p3m1.bit_length())
        A = (p3m1 * 3).bit_length()
        # A ln 2 - M ln 3 < -ln(1 - 2^(-(min_n - 1)))
        upper = -(decimal.Decimal(1) - decimal.Decimal(2) ** (-(min_n - 1))).ln()
        if rhin_lower(A) < upper:
            max_M = M
    assert max_M <= 283, f"Expected h=1 cutoff <= 283, got {max_M}"
    return max_M


def verify_h2_rhin() -> int:
    """For h = 2: valley-coupled drop bound + L1-contraction."""
    # For fixed N, log_f1(n1) + log_f2(N - n1) is maximized near n1 ~ N / log2(6) ~ 0.38685 N;
    # we check a generous window of +/- 5 around the balance point (and all n1 for N <= 40).
    def worst_upper(N: int) -> decimal.Decimal:
        best = decimal.Decimal(0)
        if N <= 40:
            n1_range = range(2, N // 2 + 1)
        else:
            c = int(N * 0.3868528)
            n1_range = range(max(2, c - 5), min(N // 2, c + 5) + 1)
        for n1 in n1_range:
            n2 = N - n1
            log_fA = -(decimal.Decimal(1) - decimal.Decimal(2) ** (-(n1 - 1))).ln()
            if (1 << N) > (1 << (n1 + 1)) + 3**n1:
                denom = (1 << N) - (1 << (n1 + 1))
                r = decimal.Decimal(3**n1) / decimal.Decimal(denom)
                log_f1 = min(log_fA, -(decimal.Decimal(1) - r).ln())
            else:
                log_f1 = log_fA
            log_f2 = -(decimal.Decimal(1) - decimal.Decimal(2) ** (-(n2 - 1))).ln()
            if log_f1 + log_f2 > best:
                best = log_f1 + log_f2
        return best

    max_M = 0
    for M in range(4, 1500):
        p3m2 = 3 ** (M - 2)
        min_N = max(4, 2 * M - 1 - p3m2.bit_length())
        A = (p3m2 * 9).bit_length()
        if rhin_lower(A) < worst_upper(min_N):
            max_M = M
    assert max_M <= 859, f"Expected h=2 cutoff <= 859, got {max_M}"
    return max_M


def verify_general_h_rhin(h: int, scan_limit: int) -> int:
    """Universal h-step exponential bound (3^17 < 2^27) + Rhin (1987)."""
    denom = 27**h - 17**h
    num_c = 10 * (17 ** (h - 1))
    max_M = 0
    for M in range(2 * h, scan_limit):
        p3mh = 3 ** (M - h)
        min_N = max(2 * h, 2 * M - h - (p3mh.bit_length() - 1))
        A = (p3mh * (3**h)).bit_length()
        x = (num_c * min_N) // denom
        if x < 2:
            max_M = M
        else:
            upper = decimal.Decimal(h) * (-(decimal.Decimal(1) - decimal.Decimal(2) ** (-(x - 1))).ln())
            if rhin_lower(A) < upper:
                max_M = M
    return max_M


def build_positive_cf_records(q_limit: int = 10**25):
    """Best positive approximations p ln 2 - q ln 3 > 0 via convergents of log_2(3)."""
    x = LOG2_3
    p_prev, p_curr = 0, 1
    q_prev, q_curr = 1, 0
    convs = []
    for k in range(120):
        a_i = int(x)
        p_next = a_i * p_curr + p_prev
        q_next = a_i * q_curr + q_prev
        p_prev, p_curr = p_curr, p_next
        q_prev, q_curr = q_curr, q_next
        diff = p_curr * LN2 - q_curr * LN3
        convs.append((k, p_curr, q_curr, diff, a_i))
        if q_curr > q_limit:
            break
        x = decimal.Decimal(1) / (x - a_i)

    best_pos = []
    for idx in range(1, len(convs) - 1):
        _, pk, qk, dk, _ = convs[idx]
        _, pprev, qprev, dprev, _ = convs[idx - 1]
        a_next = convs[idx + 1][4]
        if dprev > 0 and dk < 0:
            for j in range(a_next):
                qq = qprev + j * qk
                dd = dprev + j * dk
                if dd > 0:
                    best_pos.append((qq, dd))
        elif dk > 0:
            best_pos.append((qk, dk))

    best_pos.sort(key=lambda t: t[0])
    records = []
    min_d = decimal.Decimal("Infinity")
    for q, d in best_pos:
        if d < min_d:
            min_d = d
            records.append((q, d))
    return convs, records


def verify_barina_h75():
    """Verify zero-overlap elimination for all 1 <= h <= 75 under x_min >= 2^71 + Rhin 1987."""
    convs, records = build_positive_cf_records(q_limit=10**22)
    q37 = 4640282259296926456
    assert any(q == q37 for _, _, q, _, _ in convs), "q_37 not found among convergents"

    xmin = decimal.Decimal(2**71)
    beta = LOG2_3
    alpha_N = decimal.Decimal(2) - beta

    for h in range(1, 76):
        # 1. Lower bound from Theorem 36 + Barina x_min >= 2^71:
        #    A ln 2 - M ln 3 < h * ln(1 + 2 / 2^71)
        thresh = decimal.Decimal(h) * (decimal.Decimal(1) + decimal.Decimal(2) / xmin).ln()
        first_q = next(q for q, d in records if d < thresh)
        assert first_q >= q37, f"h={h}: expected M_min >= q_37, got {first_q}"

        # 2. Upper bound from universal h-step exponential bound (3^17 < 2^27) + Rhin (1987):
        #    At M = q_37, verify Rhin lower bound strictly exceeds the Theorem 40 upper bound.
        M = q37
        # 17 N > 7 M + 10 h (proved in Lean as N_lower_bound_17_7)
        min_N = (7 * M + 10 * h) // 17 + 1
        x = (10 * (17 ** (h - 1)) * min_N) // (27**h - 17**h)
        assert x >= 2, f"h={h}: x < 2 at M = q_37"
        A = int((decimal.Decimal(M) * beta).to_integral_value(rounding=decimal.ROUND_CEILING))
        # Upper bound: h * (-ln(1 - 2^(-(x-1)))) < 2 * h * 2^(-(x-1)) for x >= 2
        upper = decimal.Decimal(h) * (-(decimal.Decimal(1) - decimal.Decimal(2) ** (-(x - 1))).ln())
        lower = rhin_lower(A)
        assert lower > upper, f"h={h}: Rhin lower {lower} <= upper {upper} at M = q_37"

    return q37


def min_denom_in_open_interval(alpha: decimal.Decimal, beta: decimal.Decimal) -> int:
    """Hercher Lemma 22: smallest denominator of any rational in the open interval (alpha, beta)."""
    def cf(x: decimal.Decimal, n_terms: int = 160):
        a = []
        rem = x
        for _ in range(n_terms):
            q = int(rem)
            a.append(q)
            rem = rem - q
            if rem == 0:
                break
            rem = decimal.Decimal(1) / rem
        return a

    cf_a, cf_b = cf(alpha), cf(beta)
    k = 0
    while k < len(cf_a) and k < len(cf_b) and cf_a[k] == cf_b[k]:
        k += 1
    prefix = cf_a[:k] + [min(cf_a[k], cf_b[k]) + 1]
    q_prev2, q_prev1 = 1, 0
    for ai in prefix:
        q_prev2, q_prev1 = q_prev1, ai * q_prev1 + q_prev2
    return q_prev1


def verify_barina_h88():
    """Verify the 8-round Hercher bootstrap cutoffs for all 1 <= h <= 88 in HercherBootstrap.lean."""
    xmin = decimal.Decimal(2**71)
    ln_xmin = (decimal.Decimal(1) + decimal.Decimal(2) / xmin).ln()

    # Round 0: for any 1 <= h <= 88 with M >= 2h, A/M < LOG2_3 + (1/2) * ln(1 + 2/2^71) / LN2
    eps0 = (decimal.Decimal(1) / decimal.Decimal(2)) * ln_xmin / LN2
    m0 = min_denom_in_open_interval(LOG2_3, LOG2_3 + eps0)
    assert m0 >= 72057431991, f"Round 0 failed: {m0}"

    # Rounds 1..7: (M_prev, b_max, y, M_next_expected)
    rounds = [
        (72057431991, 47, 101, 1882012007945416),
        (1882012007945416, 25, 100, 397560349370386783),
        (397560349370386783, 13, 82, 4640282259296926456),
        (4640282259296926456, 8, 94, 27444133206411171953),
        (27444133206411171953, 4, 88, 77692117359936589403),
        (77692117359936589403, 2, 99, 205632218873398596256),
        (205632218873398596256, 0, 103, 5225419486637257521420827),
    ]
    for idx, (m_prev, b_max, y, m_next_exp) in enumerate(rounds, start=1):
        term_y = (decimal.Decimal(1) + decimal.Decimal(1) / decimal.Decimal(2 ** (y - 1) - 1)).ln()
        err = decimal.Decimal(b_max) * ln_xmin + decimal.Decimal(88) * term_y
        eps = err / (decimal.Decimal(m_prev) * LN2)
        m_got = min_denom_in_open_interval(LOG2_3, LOG2_3 + eps)
        assert m_got >= m_next_exp, f"Round {idx} failed: got {m_got}, expected >= {m_next_exp}"

    # Rhin (1987) upper bound: verify M_max(h) < M_7 = 5225419486637257521420827 for all 1 <= h <= 88
    M7 = 5225419486637257521420827
    for h in range(1, 89):
        min_N = (7 * M7 + 10 * h) // 17 + 1
        x = (10 * (17 ** (h - 1)) * min_N) // (27**h - 17**h)
        assert x >= 2, f"h={h}: x < 2 at M7"
        A = int((decimal.Decimal(M7) * LOG2_3).to_integral_value(rounding=decimal.ROUND_CEILING))
        # Compare in log space since x can be huge (~2.6e6 at h=88)
        lhs_log = decimal.Decimal(h).ln() - decimal.Decimal(x - 1) * LN2 + decimal.Decimal("1e-10")
        rhs_log = -RHIN_EXP * decimal.Decimal(A).ln()
        assert lhs_log < rhs_log, f"h={h}: Rhin bound failed at M7"

    return M7


def main():
    print("=== Rhin (1987) Analytic Cutoff Verification ===")
    m1 = verify_h1_rhin()
    print(f"  h = 1 (no x_min): M <= {m1}  [matches CycleBounds.lean: no_h1_cycle_of_baker_bound]")

    m2 = verify_h2_rhin()
    print(f"  h = 2 (no x_min): M <= {m2}  [matches H2Cycles.lean: no_h2_cycle_of_baker_bound]")

    m3 = verify_general_h_rhin(3, 3000)
    assert m3 == 1928, f"Expected h=3 cutoff 1928, got {m3}"
    print(f"  h = 3 (no x_min): M <= {m3} [matches GeneralHCycles.lean: no_h3_cycle_of_baker_bound]")

    q37 = verify_barina_h75()
    print(
        f"  1 <= h <= 75 (Barina x_min >= 2^71 + Rhin 1987): "
        f"M_max(h) < q_37 = {q37:,} <= M_min(h) "
        f"[matches GeneralHCycles.lean: no_cycle_h_le_75_of_barina_rhin]"
    )

    m7 = verify_barina_h88()
    print(
        f"  1 <= h <= 88 (8-round Hercher bootstrap + Barina x_min >= 2^71 + Rhin 1987): "
        f"M_max(h) < M_7 = {m7:,} <= M_min(h) "
        f"[matches HercherBootstrap.lean: no_cycle_h_le_88_of_barina_rhin]"
    )
    print("All analytic cutoffs verified.")


if __name__ == "__main__":
    main()
