# A logarithmic improvement of cubic moment interpolation

Let \(S\) be \(K\) distinct values of one fixed integer cubic on \([1,M]\cap\mathbb Z\), where \(M\le K^C\) with fixed \(C\). Denote the ordinary two-versus-two and four-versus-four energies by \(E_4\) and \(E_8\). Then there is a constant \(c=c(F,C)>0\) such that
\[
 E_8(S)\ll_{F,C} \frac{K^4 E_4(S)}{(\log(2K))^c}.                         \tag{1}
\]
This replaces the iterated-logarithm in the basic quantitative consequence of the [fixed-rank theorem](cubic-difference-dilations-in-arbitrary-rank-integer-boxes-20261204.md). The argument uses the lower logarithmic rank in [Green–Tao's quantitative Freiman–Bilu theorem, Theorem 1.7 and Remark 1.10](https://arxiv.org/pdf/math/0511069), after lifting a short interval of the *frequency* group to ordinary integers. The needed frequency progression bounds are kept when mapping back to the group.

## Large values and a torsion-free lift

Put \(t=K^4 E_4/E_8\ge1\), and use a freely padded prime frequency modulus \(P\). With \(f(\xi)=\sum_{s\in S}e_P(s\xi)\), use the high amplitude threshold \(\mu=(2t)^{-1/4}K\). The [exact large-values and trace argument](cubic-difference-dilations-in-arbitrary-rank-integer-boxes-20261204.md) gives a subset \(\Omega'\) of these true large values of size \(\gg t^{-O(1)} P E_4/K^4\) and doubling \(\Delta\ll (2t)^{O(1)}\). For reference, below the threshold the eighth moment contributes at most \(E_8/2\); the entire superlevel has size between \(P E_4/(2tK^4)\) and \(2t P E_4/K^4\); its relative energy from the trace inequality is bounded below by a fixed polynomial in \(1/t\). These are the inputs to polynomial BSG.

One of four intervals of ordinary representatives modulo \(P\), each of length \(P/4+O(1)\), contains a constant fraction of \(\Omega'\). Its lift \(U\) to that integer interval has ordinary doubling \(O(\Delta)\): ordinary sums in this interval inject modulo \(P\). Green–Tao, with their auxiliary \(\varepsilon=1\), covers \(U\) by at most \(\exp(O((2t)^B))\) proper ordinary boxes of rank \(r\ll\log(2t)\) and volume at most \(\exp(O((2t)^B))|U|\), for an absolute exponent \(B\). Remark 1.10 permits the proper boxes at the indicated cost. Pick one covering at least \(|U|\exp(-O((2t)^B))\) true large values.

## Recovering bounded multiplicity on the circle

An ordinary box of parameter rank \(r\) need not remain proper modulo \(P\). Let \(v_0\) be an actual witness in the selected ordinary box. Relative digit vectors for the witnesses lie in
\[
 C_* = \{v\in\mathbb R^r: |v_i|\le L_i,\ |d\cdot v|\le P/3\},
\]
where \(L_i\) are the side lengths and \(d\) the vector of ordinary generators. In the span of \(C_*\cap\mathbb Z^r\), the symmetric ellipsoid theorem puts an ellipsoid inside the restriction of \(C_*\) and bounds the restriction by its \(\sqrt r\) dilation. Scale the ellipsoid to a ball and use the shortest-projected-vector argument from the fixed-rank proof. It produces a proper lattice-parameter box \(Q_*\) covering these integral parameter vectors, of rank at most \(r\), parameter volume at most \(\exp(O(r^3))|C_*\cap\mathbb Z^r|\), and contained in \(B_r C_*\) with \(B_r\le\exp(O(r^2))\). To see both conclusions at once, use the coefficient bounds \(|a_i|\le\exp(O(r\log(2r)))/\ell_i\) for the reduced basis in the ball coordinate system. The shorter boxes with coefficient bounds \(\exp(-O(r\log(2r)))/\ell_i\) lie inside the original ellipsoid, and independent parameter choices in the smaller boxes give the count of lattice points needed for the volume comparison. The former coefficient bounds and reduced basis lengths also bound the physical enlargement. Dimension zero is immediate.

Project \(v_0+Q_*\) to scalar values via the affine readout of the selected integer box. All its ordinary digit vectors lie within \(O(B_r)\) translates per side of the original parameter box, so at most \((O(B_r))^r\) share any ordinary scalar value: the original box was proper. The projected scalar set is in an interval of width \(O(B_rP)\), so a residue modulo \(P\) has at most another \(O(B_r)\) distinct ordinary representatives. Therefore the projected modular progression has maximal parameter multiplicity \(T\le\exp(O(r^3))\), parameter volume \(N\), and still covers the selected witnesses. The bounds above give
\[
 N\le \exp(O((2t)^B))|U|,
 \quad N\ge |U|\exp(-O((2t)^B)),
 \quad P/N\le \exp(O((2t)^B))K^2.
\]
In the last inequality use \(E_4\ge K^2\). Its normalized mean-square amplitude, summed over all parameter vectors, is at least \(K^2\exp(-O((2t)^B))\).

## Contradiction at polynomial logarithmic scale

The [fixed-rank spectral polarity bound](prime-digit-division-and-fixed-rank-spectral-polarity.md) for multiplicity at most \(T\) replaces \(P/N\) by \(PT/N\) in the small phase-cell cardinality. Indeed the weighted indicator of the progression has sum \(N\) and physical square mass at most \(TN\); the same Parseval argument gives this replacement. Freely enlarge \(P\) so \(N\) exceeds the ordinary height of the physical output hull and the dual cell rank remains at most \(r\). For rank zero the required large set already exceeds a point. The nonzero case yields
\[
 \frac1N\sum_{\text{parameters}} |f|^2
 \ll_F \exp\!\left(O_{F,C}\!\left(\frac{\log K}{\log\log(10K)}\right)+O((2t)^B)\right)
       K^{2-1/(2r+1)}.                                                   \tag{2}
\]
Here the explicitly uniform divisor and norm losses and the geometry constants are as detailed in the fixed-rank note. Products of constants and the padded inverse factors increase only the fixed absolute exponent \(B\). Comparing this with the lower mean leads to
\[
 \frac{\log K}{2r+1}\le C_{F,C}\frac{\log K}{\log\log(10K)}+O((2t)^B).
\]
If \(t\le(\log(2K))^c\), then \(r\ll 1+c\log\log(2K)\). Choose \(c\) small first in terms of the rank constant and \(C_{F,C}\), and also so that \(Bc<1/2\). This inequality is impossible for sufficiently large \(K\), proving (1).

The relative gain in (1) is unconditional on polynomial height. An ordinary estimate \(E_4\ll K^2\) on a given support transfers it directly to the trivial sixth-power scale there. The general divisor bound for \(E_4/K^2\) can be larger than any fixed power of \(\log K\). Therefore (1) still does not imply an unrestricted fixed saving \(K^{6-\delta}\) or the frozen fifth-power estimate.
