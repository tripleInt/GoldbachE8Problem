# Joint formal-probe and actual-cubic counting improves the reduced-rank branch

Root derivation, 2026-12-02. Independently paper-audited in research-standard/mixed_rank_audit_sol.result.md. This is a universal structural improvement inside the robust-anchor reduction, not a whole-family fifth-power bound. The optional maximizing-core extraction needs a fixed retained fraction of ORDINARY energy; pruning a fraction of an arbitrary frozen subfamily alone is insufficient. A small first-moment-gap cutoff also requires its own discarded-mass budget and is not supplied just by K>M^(epsilon/4).

## Setup

Use the independently audited robust_probes_astra report. A retained row family R* on K active positive inputs has a recovery map C e_a=c_a in Z^S. Each c_a has at most seven nonzero coordinates, each +1 or -1, and

    P(a)=c_a dot (P(b))_(b in S).

Every reduced row w_r=C v_r has l1 norm at most 56. Let U=span_Q{w_r:r in R*}, of dimension d. Choose a basis from actual reduced rows. Its support union I has size at most 56d, since each basis vector has at most 56 nonzero coordinates. Put J=S\I. Every row in R* has

    sum_left c_a|J = sum_right c_a|J.

The old formal-only bound was |R*|<=C K^4(1+d)^28. We also retain the original P equality instead of discarding it.

## A sparse cubic-value closure bound

Let I0 be any m positive integer inputs in [1,M], and gamma an integer with |gamma|<=O_P(M^3). Let T be distinct positive inputs a in [1,M] such that

    P(a)=gamma + sum_(b in I0) epsilon_b P(b),

where each epsilon_b is 0,+1,-1 and at most seven are nonzero. Then

    |T| <= C_(P,eta) M^eta (1+m)^6.                (1)

Proof: zero nonzero coefficients give at most three roots. Otherwise choose one nonzero coefficient epsilon_b, leaving at most six signed anchor values, with O((1+m)^6) possible ordered padded lists. For epsilon_b=-1, the equation is a prescribed binary positive P-sum P(a)+P(b)=target; its number of ordered representations is D uniformly in the target, including the exceptional target (positivity and fixed P bound that exception by O_P(1)). For epsilon_b=+1 and nonzero target, P(a)-P(b)=target has D representations by the divisor argument. When that target is zero, a lies in P^(-1)(P(I0)), a union of at most 3m inputs, independently of the other six choices. Sum the two signs and absorb the bounded number of patterns. All represented targets have height O_P(M^3), so the divisor constant is uniform in gamma.

## Mixed orthogonality bound

Partition the active inputs by their projected coefficient vector z=c_a|J. Write T_z for a fiber, t_z=|T_z|, and

    F_z(alpha)=sum_(a in T_z) e(alpha P(a)).

On T_z the actual cubic output is gamma_z plus a signed seven-sparse combination of the actual P-values at I. Thus (1) gives

    t_max <= D (1+|I|)^6 <= C D (1+d)^6.           (2)

Consider the genuine joint generating function

    G(alpha,theta)=sum_a e(alpha P(a)) exp(2pi i (c_a|J) dot theta).

Integration of |G|^8 over alpha and theta counts all ordinary P collisions which ALSO satisfy the projected formal equality on J. Every row in R* satisfies both, so |R*| is at most this joint count. This is imposing an extra equality already satisfied by the retained family, NOT removing a random weight or replacing a fixed trajectory by its average.

For each fixed alpha, the Fourier characters in theta are seven-sparse with each individual exponent +/-1. The dimension-independent Laurent hypercontractive bound, already audited at exponent16, also holds at exponent8, with an absolute constant C7. After grouping equal projected characters it gives

    integral_theta |G(alpha,theta)|^8
        <= C7 (sum_z |F_z(alpha)|^2)^4.

Apply Minkowski in alpha and the universal actual-cubic E8 bound on each T_z:

    |R*| <= C7 (sum_z E8(P,T_z)^(1/4))^4
          <= C7 D (sum_z t_z^(3/2))^4
          <= C7 D K^4 t_max^2.                   (3)

Combining (2) and (3), and allocating smaller intermediate height exponents, gives

    |R*| <= C_(P,eta) M^eta K^4 (1+d)^12.         (4)

No unproved full E8 fifth-power estimate is used: the only scalar input in (3) is the known sixth-power bound. Constants in the seven-sparse inequality are dimension-independent and fixed; no growing-degree loss is hidden in D.

## Consequences and remaining gap

If R* retains >=3/4 of a family with E>=K^(6-tau), (4) forces

    1+d >= C_(P,eta)^(-1/12) M^(-eta/12)
            K^((2-tau)/12).

In the near-sixth-power regime and with adjustable subpower height losses this is d>=K^(1/6-o(1)), improving the earlier K^(1/14-o(1)). Every prescribed low-rank branch with d<=K^(1/12) has target-scale mass, improving the earlier exponent1/28 threshold. Neither conclusion bounds the large-d branch; the upper anchor count is still roughly K^(2/7+o(1)).

If the original support is selected by the norm-maximizing core construction, (3) and maximality at q=11/2 also force at least one projected fiber of size a constant fraction of K (constants depend only on the fixed degree-seven inequality), because sum t_z^(q/4)<=K t_max^(q/4-1). Such a fiber retains a constant fraction of the core energy by the hereditary lower bound. The precise retained row family versus full-support energy must be checked before iterating this extraction. This optional iteration is not asserted as a completed bridge to the fifth power.
