# Independent root check of Astra's seven-anchor closure improvement

Status: independently paper-audited in ../research-standard/closure_five_audit_sol.result.md. The idea was reported by graph_mixed_core_astra during its active phase. This note reconstructs the grouping argument independently; it is not the worker's final report and is not Lean verified.

Let P be a fixed integral cubic, S subset [1,M] with m=|S|, and gamma a fixed integer or rational of polynomial height. Let T subset [1,M] consist of distinct positive integer inputs such that

    P(a) = gamma + sum_(i=1)^L epsilon_i P(s_i),

where s_i in S, epsilon_i in {-1,1}, and L<=7. Terms and signs may depend on a. For each input choose one such representation. Split into finitely many classes by L and sign pattern. Cubic values can have multiplicity at most 3. The uniform nonzero-difference divisor bound is denoted D=C(P,eta)M^eta.

## Seven terms

For a fixed pattern with L=7, group the chosen representations by the partial sum of the first five signed anchor terms. Assign each a to exactly one group. There are at most C m^5 groups, with disjoint input sets T_u of cardinalities n_u and total n.

If a,a' belong to the same group, then

    P(a)-P(a') = epsilon_6[P(s_6)-P(s'_6)]
                 +epsilon_7[P(s_7)-P(s'_7)].

There are at most C m^4 possible right-hand-side values. For any nonzero value, at most D ordered pairs of original positive inputs realize it, across all groups together. Disjointness is essential: a pair of inputs can be counted in at most one group. P(a)=P(a') contributes at most 3n ordered pairs. Hence

    sum_u n_u^2 <= 3n + C D m^4,
    n^2 <= C m^5 n + C D m^9.

Solving this quadratic inequality gives n<=C m^5+C sqrt(D) m^(9/2)<=C D m^5 for m>=1,D>=1. Summing the finitely many sign/length patterns does not change the power.

For L=6 use four partial terms and two residual terms, obtaining n<=C D m^4. For L=5 use three partial terms and two residual terms, obtaining n<=C D m^(7/2). For L<=4 the earlier divisor argument gives O(D(1+m)^3) or better. L=0 costs at most three inputs. Thus the full seven-term closure has at most

    C(P,eta) M^eta (1+m)^5

distinct positive integer inputs. The offset cancels within every group, so its height is not needed for the pair-difference step itself.

## Mixed-rank consequence

Use precisely the ORIGINAL seven-sparse recovery map in mixed-anchor-rank-bound.md. A basis of d actual reduced rows has support union I of size <=56d. On a fixed projected J=S\I fiber, the offset is fixed and the remaining actual P-value is a signed combination of at most seven anchors from I. The preceding result gives

    t_max <= D(1+d)^5.

The already audited mixed formal/actual moment gives |R_*|<=D K^4 t_max^2, so after adjusting intermediate eta,

    |R_*| <= D K^4(1+d)^10.

Near-sixth-power rows force d>=D^-1 K^((2-tau)/10), or K^(1/5-o(1)) with subpower losses. The low-rank target branch extends to d<=K^(1/10) before budgeting height factors. This does not establish such a rank bound for the full family.

## General length and the remaining tradeoff

For a fixed length L and an integer 0<r<L, group by L-r partial terms and leave r residual terms. The same proof gives

    n <= C_L [m^(L-r) + sqrt(D) m^((L+r)/2)].

Use also the original fixed-(L-1)-anchors binary-divisor estimate where it is stronger. All constants depend on fixed L. This reduces the cost of long formulas but does not make it uniform when L grows. It cannot be inserted into the six-helper K^(1/6) construction without its actual path length.

This grouping uses the globally bounded nonzero P-difference fibers. It is a quantitative structural improvement; no whole-family E8 saving or final K^5 proof is claimed.

## Root addendum: fixed local denominators (independently audited)

Suppose the representations instead have k_a P(a)=k_a gamma+sum_(i<=L) epsilon_i P(s_i), with 1<=k_a<=h and fixed L,h. Split first by k_a. Within each class, two inputs in the same partial-sum group have P-difference equal to 1/k_a times a residual anchor difference. The number of possible targets is still at most m^(2r); only integer targets can occur for actual pairs, and the same nonzero P-difference bound applies. Therefore the preceding closure bound holds with a further factor depending on fixed h, for an arbitrary fixed cubic P. No estimate for the different equation kP(a)-P(b)=T is needed in this grouping argument.

Consequently a bounded rational recovery map with numerator length <=L and local denominators <=h should have the same mixed-rank exponent 2 beta_L, where beta_L is the minimum of max(L-r,(L+r)/2) over integer 0<r<L (together with valid small-length bounds). The joint torus uses a fixed common denominator, and its Laurent-moment constant depends on fixed L,h. This improves the earlier crude rational-map exponent2L for general P, without using the pure-cube diagonal elliptic theorem. It still does not give exponent10 to long formulas.

This addendum was independently checked in ../research-standard/common_level_audit_sol.result.md. In particular, fixing k_a for a single projected fiber leaves its offset unchanged, and the Laurent constants depend on fixed L,h. At length two use the grouping exponent3/2 for arbitrary k, not the integral binary estimate. Nothing here makes growing L or h free.
