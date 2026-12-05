# Logarithmic growth and energy decay for actual cubic binary sums

Let \(S\) consist of \(K\) distinct values of a fixed integer cubic on \([1,M]\), with \(M\le K^C\) for fixed \(C\), and write \(B=S+S\). Then for some \(c=c(F,C)>0\),
\[
 |3S|\gg_{F,C}|B| (\log(2K))^c,\qquad
 E^+(B)\ll_{F,C}\frac{|B|^3}{(\log(2K))^c}.                            \tag{1}
\]
Here the additive energy of \(B\) uses weight one for every distinct obtainable pair-sum. Unlike a comparison with \(K^4E_4(S)\), the second assertion is relative only to the trivial maximum for this unweighted set. No analytic phase selection or modular wrapping is needed.

For a positive monotone tail, factoring a two-term cubic sum after integral centering gives at most a divisor-scale number of ordered representations of each sum. The centered cubic is \(x^3+\lambda x\), and the factor is the positive sum of the two centered inputs, with quadratic cofactor. The omitted bounded input tail contributes at most a bounded multiple for each particular sum, as the original cubic has degree three. Equivalently one can restrict to the main positive tail and appeal to the cubic difference factorization and Cauchy–Schwarz. Thus \(|B|\ge K^2\exp(-C_0\log K/\log\log(10K))\) with \(C_0=C_0(F,C)\). For the following argument any subset \(U\subset B\) with
\[
 |U|\ge K^2\exp(-C_1\log K/\log\log(10K))                              \tag{2}
\]
is acceptable, for any fixed \(C_1>0\).

Suppose \(|U+U|/|U|\le(\log(2K))^a\). By [Green–Tao, Theorem 1.7](https://arxiv.org/pdf/math/0511069), with their auxiliary \(\varepsilon=1\), there is a cover of \(U\) by at most \(\exp(O((\log K)^{aB_0}))\) translations of an ordinary box of rank \(r\le C_2(1+a\log\log(2K))\) and volume at most \(|U|\). An absolute \(B_0\) absorbs the logarithms in that theorem. Select one box \(G\) with at least \(|U|\exp(-O((\log K)^{aB_0}))\) pair sums. Choose one actual representation of each of these elements of \(B\), and pin its first cubic value by pigeonhole. This leaves at least \((|U|/K)\exp(-O((\log K)^{aB_0}))\) distinct actual cubic values in one translate of \(G\).

The [explicit fixed-rank arithmetic digit-counting bound](cubic-difference-dilations-in-arbitrary-rank-integer-boxes-20261204.md) gives \(n^{2+1/r}\ll_F D C_F^{r+1}|G|_{\mathrm{vol}}\) on any such cube occupancy, where \(D\le\exp(C_3(F,C)\log K/\log\log(10K))\). Since \(|G|_{\mathrm{vol}}\le K^2\), comparing with (2) yields
\[
 \frac{\log K}{2r+1}
 \le (C_1+C_3)\frac{\log K}{\log\log(10K)}+O((\log K)^{aB_0}+r+1).
\]
Rank zero cannot cover the given many distinct values. Choose \(a>0\) small in terms of \(C_1,F,C\) and \(C_2\), with \(aB_0<1/2\). Then the inequality is impossible for large \(K\). Every \(U\) satisfying (2) therefore has doubling at least a fixed positive power of \(\log K\). Taking \(U=B\) gives this for \(|4S|/|2S|\). If \(|3S|\le L|2S|\), Plünnecke applied with base \(2S\) and increment \(S\) gives a nonempty \(X\subseteq 2S\) with \(|X+4S|\le L^4 |X|\); hence \(|4S|/|2S|\le L^4\). This proves the first assertion of (1) after reducing the exponent.

Finally, if \(E^+(B)\ge |B|^3/(\log K)^b\), polynomial Balog–Szemerédi–Gowers gives \(U\subset B\) with \(|U|\ge |B|/(\log K)^{O(b)}\) and doubling at most \((\log K)^{O(b)}\). The set still satisfies (2), with \(C_1=C_0+1\) for all large \(K\). Choose \(b\) small so the doubling bound contradicts the preceding theorem. This proves (1) for a common positive exponent.

The estimate applies directly to the unweighted three-versus-three mixed intersection by Cauchy–Schwarz against \(E^+(S)\). Recovering the original eighth moment involves representation weights \(r_{S+S}\), and recovering a fixed power would also require a stronger quantitative transfer. Neither conclusion is included in (1).

A later real-space transfer extracts a nearly constant-weight core of the actual pair-mask energy; this also gives an absolute logarithmic saving on the frozen rows admitting a light binary pairing on both sides. [Weighted transfer and the heavy residual branch](primal-weighted-binary-core-and-light-frozen-pairings-20261204.md)
