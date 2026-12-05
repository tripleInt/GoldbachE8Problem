# Two true chord sections on the same composite edge and separation of their raw increments

Work on the actual near-six integer core with \(S=F(A)\), \(B=2S\), \(M\le K^{2+\rho}\), the near-minimal raw fourth energy, the binary divisor bound \(D=K^{o(1)}\), and fixed signed scalar sumsets of size at most \(K^{2+o(1)}\). Use the positive monotone centered cubic tail. Let the small primes be drawn from one window of scale \(R=K^\beta\), \(0<\beta<1/2\) fixed, and large primes from a window of scale \(P=K^{2-\beta}\). The actual shared large prime is denoted \(p\). The fixed family of small-prime products \(M_i\) satisfies \(M_i<K^{1-\epsilon}\), and its lcm \(Q_*<K^{2-\lambda}\) for fixed positive \(\epsilon,\lambda\). Include the composite view \(M_i=qr\) for two different small primes when applying the final separation estimate. Set \(n_i=K^2/M_i,\ H=K^2/Q_*\). All estimates admit the usual adjustable incoming losses. Choose \(\rho\) sufficiently small relative to the fixed savings.

## Synchronized true chord replacements on the rich composite joins

For each typical \(\ell\) choose the positive genuine \(\ell\)-edge scalar section from [the native binary-anchor replacement proof](native-chord-replacements-on-common-binary-anchor-shifts-20261204.md). Its domain \(R_\ell\subseteq\mathbb F_p\) has \(pK^{-o(1)}\) values and
\[
 s_\ell(t)=F(c_\ell(t))-F(d_\ell(t))\equiv t\pmod p,\qquad
 c_\ell(t)>d_\ell(t),\quad \ell\mid c_\ell(t)-d_\ell(t).
\]
Make the section depend only on its own \(\ell,p\), the original core, and a fixed deterministic tie-breaking rule. The scalar recovery cost is \(D\). To see the domain estimate at these scales, the number of genuine raw \(\ell\)-edges is \(P K^{\pm o(1)}\) by the usual raw-modulus cleaning and Cauchy, with at least \(P K^{-o(1)}\) distinct scalar values. For a fixed admissible \(\ell\), the mean sum of squares of their \(p\)-residue occupancies is \(P K^{o(1)}\), by counting large prime divisors of nonzero differences. Equivalently the full-core packing modulo \(p\ell\), when available, directly bounds every occupied fibre by \(K^{o(1)}\). Positive orientations suffice. A power-small number of root deletions for the other marks can be included in the common primary input, leaving the already fixed auxiliary selectors alone.

The original primes can be chosen jointly with \(R_*=\bigcap_{\ell}R_\ell\) of size \(pK^{-o(1)}\). In fact independently sample a fixed number \(s\) of small primes from the same positive-proportion good pool for the fixed \(p\). For \(\pi(t)=\Pr_\ell(t\in R_\ell)\), Jensen gives \(\mathbb E|R_*|=\sum_t\pi(t)^s\ge p(\mathbb E_t\pi(t))^s=pK^{-o(1)}\). Tuples with repeated primes cost a power-small proportion. All fixed arithmetic exclusions with power-small failure probability can be imposed before the final pinning: their effect on the expectation is at most \(p\) times that probability. In using the usual adjustable Markov tolerances one first chooses the tolerances in the other typicality estimates and then much smaller losses for the individual sections. The mixed planar-energy typicality established below is one of these simultaneous exclusions. For prescribed disparate prime pools use independent fixed additive offsets per pool instead of asserting a common \(R_*\).

For the two prime sections \(q,r\) discard the locations where \(s_q(t)=s_r(t)\). This costs at most \(K^{2+o(1)}/(qr)=(P/R)K^{o(1)}\) locations: the common scalar belongs to \((S-S)\cap qr\mathbb Z\), and disjoint translates by \(B\bmod qr\) representatives give the bound. Here \(|B\bmod qr|\ge qrK^{-o(1)}\) follows from the typical \(Q_*\) occupancy. The same exclusion may be imposed on every distinct pair of the fixed list of original small primes.

There are two options for the primary external anchor. One may fix in advance any genuine external binary anchor \(b_0\in B\) of the actual full \(3S\) charts and then vary a free native shift \(z\in\mathbb F_p\). Alternatively there is one global offset \(k\in\mathbb F_p\) with sufficiently many actual binary anchors \(b\in B\) supporting the construction at \(z=b+k\bmod p\). For the second claim average initially in \(k\): for every \(b\), every common primary root \(x\) meets \(z+F(x)\in R_*\) with probability \(|R_*|/p\). Thus some fixed \(k\) gives \(|B|K^{-o(1)}\) anchors at which the common accepted root set has size \(K^{1-o(1)}\), after rebudgeting the small losses. With the fixed anchor the same argument gives \(pK^{-o(1)}\) free shifts.

For each accepted root \(x\), add the class datum
\[
        U_{\ell,z}(x)=s_\ell(z+F(x))-F(x)
\]
to the actual \(\ell\)-mark. At a fixed \(z\) this is in \(S-2S\), equals \(z\bmod p\), and equals \(-F(x)\bmod\ell\). Consequently, for every raw \(\ell\) class it has only \(K^{o(1)}\) values, by \(p\ell\)-packing. The actual raw carry and genuine binary-anchor chart error are also kept. In the \(M_i\)-view there are at most \(M_i K^{O(\rho)+o(1)}\) refined classes. Cauchy gives \(n_iK^{-O(\rho)-o(1)}\) genuine nonzero edges inside them because \(M_i<K^{1-\epsilon}\). On **each** such edge \(e=(x,y)\),
\[
 \delta_e=F(x)-F(y)
      =s_\ell(z+F(x))-s_\ell(z+F(y))\quad\text{for every }\ell\mid M_i .
 \tag{1}
\]
This is additional to the original exact \(p,\ell\) table and raw-digit marks for that edge and chosen external anchor.

Apply the [common-jump and common-cube argument](common-vertical-cubes-in-every-fixed-popular-marked-jump-20261204.md) to these refined classes at every good anchor and corresponding shift. The ordinary scalar sets belong to the same bounded signed sumsets as before, and the whole-population upper bounds on frozen errors persist. In particular at least \(HK^{-O(\rho)-o(1)}\) nonzero common jumps \(T\in Q_*\mathbb Z\) support at least \((\prod_i n_i)K^{-O(\rho)-o(1)}\) simultaneously frozen joined assignments at that anchor/shift. There are at most \(HK^{o(1)}\) possible integers \(T\), independent of the anchor. For each \(T\), the full number of genuine tuples of witnessed quartets before testing the anchor/shift is \((\prod_i n_i)K^{o(1)}\) at most, since fixing a first edge leaves only \(D\) choices for the second. Summing and popularizing twice yields \(HK^{-O(\rho)-o(1)}\) jumps each with \((\prod_i n_i)K^{-O(\rho)-o(1)}\) genuine frozen tuples, **each of which** admits \(pK^{-O(\rho)-o(1)}\) common native shifts in the fixed-anchor version, or \(|B|K^{-O(\rho)-o(1)}\) actual common binary anchors in the aligned version. In the latter the anchors give at least \(pK^{-O(\rho)-o(1)}\) different native shifts since a \(B\bmod p\) fibre has at most \((K^2/p)K^{o(1)}\) values. Every occurrence of (1) here uses the same chosen sections, and all constituents of each composite view act on its very same true edges. The construction selects its jumps together with the refined witnesses.

## An arithmetic obstruction to matching the two native raw increments

Let \(D_q,D_r\) be the *full*, \(p\)-independent sets of planar true \(\ell\)-chord points
\[
       D_\ell=\{(F(c)-F(d),(c-d)/\ell):c,d\in A,\ c>d,\ \ell\mid c-d\}.
\]
Typical small primes have \(|D_\ell|=P K^{\pm o(1)}\), and every scalar fibre has at most \(D\) points by the nonzero difference divisor bound. The verified [polynomial-observation expansion](arbitrary-polynomial-observations-of-integer-pairs-20261204.md) gives \(E_4(D_\ell)\le P^{3-\sigma}K^{o(1)}\) for a fixed \(\sigma>0\); scaling the raw coordinate by \(\ell^{-1}\) preserves the energy. Removing points from these full populations for the construction of sections can only decrease the bounds below.

Write \(g_\ell(v,w)=r_{D_\ell-D_\ell}(v,w)\), where \(v\) is the ordinary scalar difference. For a typical ordered small-prime pair \(q,r\),
\[
    \sum_{v\ne0,\,r\mid v,w}g_q(v,w)^2
                  \le P^{3-\sigma}K^{o(1)}/R,
       \quad
    \sum_{v\ne0,\,q\mid v,w}g_r(v,w)^2
                  \le P^{3-\sigma}K^{o(1)}/R .
\]
Indeed a nonzero polynomial-height \(v\) admits only boundedly many candidate divisors \(r\); average each expression over the *other* prime. Allow arbitrarily small fixed Markov losses as required for joint choices. For the cross difference histogram
\[
       N(a,b)=\#\{(u,v)\in D_q\times D_r: u-v=(a,b)\}
\]
its squared sum equals \(\sum_{v,w}g_q(v,w)g_r(v,w)\). The nonzero scalar differences in this product are divisible by \(qr\), so Cauchy gives \(P^{3-\sigma}K^{o(1)}/R\). For \(v=0\), each graph has only \(DPK^{o(1)}\) ordered equal-scalar pairs in total, which gives the crude sufficient bound \(D^2P^2K^{o(1)}\). Now average over the *independent large prime* \(p\). Each nonzero \(a\) admits only boundedly many such prime divisors. Hence, jointly typically in the three primes,
\[
 \mathcal C_{q,r,p}
   =\sum_{a\ne0,\,p\mid a}\sum_b N(a,b)^2
   \ \le\ K^{o(1)}\left(P+\frac{P^{2-\sigma}}R\right).
 \tag{2}
\]
The large-prime averaging concerns the full \(D_q,D_r\) chosen before \(p\), so (2) is valid for **every** choice of the later \(p\)-dependent sections and anchors. Both the first restriction on \(v\) and the second filter on \(a\) are needed to retain this saving through all \(0<\beta<1/2\).

On the remaining common section domain define
\[
 A_t=s_q(t)-s_r(t)\in p\mathbb Z\setminus\{0\},\qquad
 B_t=\frac{c_q(t)-d_q(t)}q-\frac{c_r(t)-d_r(t)}r .
\]
The multiplicity of any joint value \((a,b)\) among \(t\) is at most \(N(a,b)\). In a composite replacement (1), put \(t=z+F(x),\,t'=z+F(y)\). Then \(A_t=A_{t'}\) as ordinary integers, and \(B_t-B_{t'}\) is exactly the discrepancy of the **two normalized native raw increments** of the \(q\)- and \(r\)-sections. For any given integer \(d\), even chosen after seeing the primes and the sections,
\[
 \#\{(t,t'):A_t=A_{t'},\ B_t-B_{t'}=d\}
     \le \sum_{a\ne0,\,p\mid a,b}N(a,b)N(a,b-d)
     \le \mathcal C_{q,r,p}.
\]
For any given \(t,t'\) in (1), the first original composite edge has at most \(D\) choices from its nonzero ordinary scalar \(\delta_e=s_q(t)-s_q(t')\), and it determines \(z\). Each \(B_t\) is \(O(PK^\rho)\), so any specified \(d\bmod p\) admits only \(O(K^\rho)\) ordinary lifts in this count. Therefore, for any menu of \(J\) large-prime residues, the total number of composite-edge/shift incidences having their two native raw increments differ by a menu entry is at most
\[
      D\,J K^{\rho+o(1)}\left(P+\frac{P^{2-\sigma}}R\right).
 \tag{3}
\]
The actual rich-join target is \(p n_{qr}\asymp P^2/R\), times the compensating product of the other view sizes and the small inherited losses. Dividing (3) by this target gives
\[
       J K^{\rho+o(1)}\left(R/P+P^{-\sigma}\right).
\]
Thus menus of \(K^c\) arbitrary large-prime residues still save a fixed power for any sufficiently small fixed \(c>0\), on choosing \(\rho\) and the incoming losses sufficiently small. If original binary anchors vary in the aligned version each native shift represents at most \(K^{2+o(1)}/P\) anchors, exactly the conversion between the two target counts. For the fixed-anchor version the menu may depend on both genuine tables, the initial anchor, the selected ordinary \(T\), and the complete true witness choices in **all other views**: fix those other choices first, and a chosen first composite edge then has at most \(D\) second-edge completions at \(T\). A menu may also depend on the composite view's original cross label by paying the number \(Q_*/(qr)\) of such labels, so \(JQ_*/(qr)\le K^c\) suffices. In particular there is no such loss when \(Q_*=qr\), still permitting both singleton and the composite views on the rich joins. The estimate does not permit a menu selected separately for each tested auxiliary shift or each unconditioned target edge after \(p\) is known.

These are ordinary cubic chord sections and the original shared fitted tables on the very same rich frozen joins. Synchronizing the true scalar differences does not force even a short list of mutual normalized-raw discrepancies. This estimate gives a power saving for the stated compatibility condition, not the scalar eighth moment.

### Adaptive algebraic relations at the two native endpoints

The two endpoint quantities \(B_t,B_{t'}\bmod p\) can themselves be tested nonlinearly. Set \(N_0(a)=\sum_b N(a,b)\). The scalar-only analogue of the two-stage restriction in (2) gives, on the same typical prime tuple,
\[
 S_0:=\sum_{a\ne0,\,p\mid a}N_0(a)^2
             \le K^{o(1)}(P+P^2/R).
\]
Indeed the scalar histogram of a full \(\ell\)-chord section, with the full planar fibres weighted, has fourth energy at most \(D^{O(1)}P^3K^{o(1)}\). On nonzero within-section differences \(\delta\) average divisibility by the other small prime as before; at zero the two whole equal-scalar pair populations cost \(D^{O(1)}P^2K^{o(1)}\). Average nonzero cross offsets over \(p\) exactly as in (2). With \(N_p(a,v)=\sum_{b\equiv v(p)}N(a,b)\), the physical bound on \(b\) gives \(\sum_{a\ne0,\,p\mid a,v}N_p(a,v)^2\le O(K^\rho)\mathcal C_{q,r,p}=S_1\) as an upper bound.

For **each exact ordinary** \(a\ne0\) divisible by \(p\), choose an arbitrary list of nonzero bivariate polynomials over \(\mathbb F_p\), of total degree at most \(J\), after the other permitted data in (3) are fixed. The menu may vary freely with \(a\); no factor counting the possible \(a\)'s is incurred. Constant nonzero polynomials contribute nothing. Testing their zero sets on \((B_t\bmod p,B_{t'}\bmod p)\), among assignments with \(A_t=A_{t'}=a\), covers at most
\[
       O\!\left(J S_1+\sqrt{J S_1 S_0}\right)
\]
ordered section argument pairs, summed over \(a\). To check this, take the product of the listed polynomials for each \(a\). It is nonzero; take \(J<p\). There are at most \(J\) abscissae and at most \(J\) ordinates at which the associated univariate polynomial vanishes identically. Outside these exceptional lines the zero relation has at most \(J\) neighbors in either orientation. The inequality \(2uv\le u^2+v^2\) there gives \(J S_1\). For the exceptional coordinates \(V_a\), Cauchy bounds \(\sum_a N_0(a)\sum_{v\in V_a}N_p(a,v)\) by \(\sqrt{J S_1 S_0}\), and likewise for the opposite orientation. Divisor recovery handles the primary edge as in (3). Relative to \(P^2/R\), both terms save a fixed power even for \(J=K^c\) with \(c>0\) sufficiently small. This includes vertical and horizontal factors, as well as arbitrary bounded-neighbor relations on both sides for the first term. It is a large-prime test on two normalized raw readings of **simultaneously exact genuine cubic completions**, with their common ordinary scalar offset kept exactly. It does not assert their uniform distribution in macroscopic subdivisions of \(\mathbb F_p^2\).

For a genuinely independent additional prime \(s\asymp K^\gamma\) of sufficiently small fixed exponent one also obtains a coarse-volume test on these same two endpoints. After \(q,r,p\) and the histogram are fixed, divisor averaging of every nonzero ordinary \(b-b'\) gives
\[
  \sum_{a\ne0,\,p\mid a,v\bmod s}
       \Big(\sum_{b\equiv v(s)}N(a,b)\Big)^2
       \le K^{o(1)}\big(\mathcal C_{q,r,p}+S_0/s\big)
\]
for a typical \(s\). Choose \(\gamma\) below the fixed ratio saving \(\mathcal C_{q,r,p}/(P^2/R)\), in exponent notation \(\gamma<\min((2-\beta)\sigma,2-2\beta)\). For each exact \(a\), any adaptive subset of \(\mathbb F_s^2\) of size at most \(s^2 K^{-\tau}\) contributes by Cauchy at most \(sK^{-\tau/2}\sum_v N_s(a,v)^2\). Summing in \(a\) costs altogether \(K^{-\tau/2+o(1)}P^2/R\). Thus the joint test covers only a power-small share of the rich assignments for sufficiently small incoming losses. Here \(s\) is an auxiliary test prime; no unchanged density after additionally requiring the primary edge to be marked by \(s\) is claimed.

## Testing the true raw mismatch of the original composite edge

An independently specified source-dependent menu can be handled by reversing the order of two counts. After \(q,r\) and before \(p\), attach to each nonzero ordinary scalar difference \(\delta\) a set \(L_\delta\) of at most \(J\) ordinary integers. Its entries may be otherwise arbitrary. For the full prime-independent \(q,r\) chord populations, the total number of two \(q\) chords and two \(r\) chords whose scalar increments both equal \(\delta\) and whose normalized raw increments have difference in \(L_\delta\), summed over nonzero \(\delta\), is at most
\[
 \begin{aligned}
 \sum_{\delta\ne0}\sum_{d\in L_\delta}\sum_w
               g_q(\delta,w)g_r(\delta,w-d)
 &\le J\left(\sum_{\delta\ne0,\,r\mid\delta,w}g_q(\delta,w)^2\right)^{1/2}
        \left(\sum_{\delta\ne0,\,q\mid\delta,w}g_r(\delta,w)^2\right)^{1/2}\\
 &\le J\,P^{3-\sigma}K^{o(1)}/R .
 \end{aligned}
\]
For a paired realization at synchronized large-prime arguments, the ordinary cross offset \(a\) of its two starting chord scalars must be divisible by \(p\). The case \(a=0\) was removed from the domain. Each realization thus admits only boundedly many candidate large primes. For a typical \(p\) the number of these synchronized realizations in all subsequently chosen sections is at most \(J P^{2-\sigma}K^{o(1)}/R\). As above the primary edge has at most \(D\) preimages. This applies simultaneously to any fixed number of preassigned menu families; an additional \(K^\upsilon\) possibilities are permitted at their explicit union cost. It does not cover arbitrary menus of functions of \(\delta\) selected after \(p\).

For the particular test of compatibility with the *true original raw increments*, take \(L_\delta\) to contain all
\[
             d_e=(x-y)/q-(x-y)/r=(r-q)(x-y)/(qr)
\]
from genuine composite edges of that scalar. This is a collection of at most \(D\) entries independently of \(p\). To make exactly this test modulo the actual shared \(p\), refine each primary \(\ell\)-class by the two bin indices of \(x/\ell\) and of \((c_\ell(z+F(x))-d_\ell(z+F(x)))/\ell\) in half-open real intervals of length \(p/16\). Each index has \(O(K^\rho)\) possibilities. On the resulting primary edge, each of the primary and native normalized raw increments has absolute value less than \(p/16\), so the tested native discrepancy minus \(d_e\) has absolute value less than \(p\). Congruence to zero modulo \(p\) is therefore an ordinary equality. The refined common-jump construction loses only an additional \(O(\rho)\) in the exponents. The preceding bound proves that the congruence
\[
       B_t-B_{t'}\equiv (r-q)(x-y)/(qr)\pmod p
\]
can hold on only a power-small fraction of these true composite edge/shift joins. The same argument allows a preassigned \(K^c\)-element ordinary list of small perturbations around \(d_e\), for sufficiently small \(c\) and perturbations whose absolute values are less than \(p/4\). The original source targets need not be replaced by a diagonal model to obtain this obstruction.

## Common cube directions that are themselves genuine two-root cubic differences

There is a direct integer strengthening for a subsystem of views with \(N=\operatorname{lcm}_i M_i<K^{1-\epsilon}\), including \(q,r,qr\) at every \(\beta<1/2\). It also works with arbitrary overlapping authentic marks of polynomially different sizes subject to this lcm bound. Let \(E_i\) be ANY selected sets of genuine \(M_i\)-edge scalars of size \(n_i K^{-O(\rho)-o(1)}\) within the core. One may use the bases left by a previously fixed popular jump or an entire fixed-dimensional vertex offset pattern in any of the views. All ingredients may be selected after the actual shared large prime and its tables. The source roots are partitioned into at most \(N K^{O(\rho)+o(1)}\) authentic composite classes \(C\), including all original root/carry/table-error marks at a fixed genuine anchor, on \(K^{1-O(\rho)-o(1)}\) roots. For each such class consider the integer map
\[
      (x,y_1,\ldots,y_s)\longmapsto (y_i-F(x))_{i=1}^s,\quad
                       x\in C,\quad y_i\in E_i .
\]
At each coordinate its image lies in a fixed signed scalar sumset (in the basic case \(S-2S\)) and in the single residue \(-F(C)\bmod M_i\). Disjoint translations by \(B\bmod M_i\) bound the coordinate image by \(n_iK^{o(1)}\), independently of this class and all later choices. Two tuples with the same image have scalar differences \(y_i-y_i'=F(x)-F(x')\) in all views. Hence classwise Cauchy and summation give
\[
 \sum_C\sum_{x,x'\in C}\prod_i r_{E_i-E_i}(F(x)-F(x'))
       \ \ge\ \left(\sum_C|C|^2\right)\prod_i n_i\,K^{-O(\rho)-o(1)}
       \ \ge\ n_N\prod_i n_i\,K^{-O(\rho)-o(1)} .
\]
Here \(n_N=K^2/N\). The diagonals cost \(K\prod_i n_iK^{o(1)}\), power-smaller. Cauchy/popularity, the upper \(n_N K^{o(1)}\) on source edges, and the nonzero cubic difference divisor bound give \(n_N K^{-O(\rho)-o(1)}\) distinct nonzero **genuine composite cubic differences** \(T=F(x)-F(x')\), each admitting at least \(n_i K^{-O(\rho)-o(1)}\) real witnesses \(y_i,y_i-T\in E_i\) in every view. The source pair is itself marked by \(N\) with all constituent charts on its two actual roots. Orient positively using symmetry of the representation counts.

Applying this repeatedly with \(E_i=E_i(\Xi)\), the bases carrying every translate of the existing scalar pattern \(\Xi\), gives fixed-dimensional common cubes whose **added directions are all genuine \(N\)-marked two-root output differences**. At each stage exclude the finitely many directions causing overlaps. Their mass is power-small since \(n_N\ge K^{1+\epsilon}\). The fixed-nonzero-difference freezing bounds of the original common-jump proof give simultaneous frozen parallel joins as before. This conclusion holds for newly added directions even when the initial shift or cube was fixed previously; the preexisting directions need not be two-root differences. Other original views of a larger lcm can first supply such a fixed initial cube and can be kept as separate populations, but the assertion about genuine new directions only covers the subsystem whose lcm is \(<K^{1-\epsilon}\).

In fact an entire subset of the same authentic source class can be copied by ordinary scalar translations into all the prescribed \(E_i\). For each nonempty \(C\), averaging the map's fibre size gives translations \(\zeta_i\) and \(C'\subseteq C\) with \(|C'|\ge |C|K^{-O(\rho)-o(1)}\) and \(F(C')+\zeta_i\subseteq E_i\) simultaneously. Its \(h\)-th moment for any fixed \(h\) gives \(\gg |C|^h\prod_i n_i K^{-O_h(\rho)-o(1)}\) choices of \(h\) original roots in this class and compatible translation vectors. For classes of size a fixed power of \(K\), remove repeated source vertices at the usual power-small cost. This preserves all pairwise directions between those actual source roots on the same scalar patterns. When \(N>K^{1+\epsilon}\) the elementary diagonal in the displayed count dominates the expected genuine source-chord population; the old unrestricted \(2S-2S\) directions apply in the wider regime.

## What scalar-only spectral alignment can and cannot distinguish

For comparison set \(n\asymp P/R\) for the genuine directed \(qr\)-marked edges before any anchor. For each edge put \(\delta=F(x)-F(y),\,Y=\delta/(qr)\), \(h=\delta\bmod p\). The full \(p,q\) binary-fit packing and the divisor bound give at most \(K^{o(1)}\) edges per \(h\). The mixed Fourier coefficients
\[
   \Omega(a,t)=n^{-1}\sum_e e_r(aY)e_p(th),\quad a\bmod r,\quad t\bmod p
\]
are real and at least \(-K/n\) for the full directed raw-class edge population as they are classwise squared exponential sums with the diagonal removed. With \(n\) here take the actual edge count; truncation of full *raw root classes* is permitted. For each \(a\), Parseval gives \(\sum_t|\Omega(a,t)|^2\le RK^{o(1)}\).

Take a genuinely fitted large-axis table \(H(z)\) for \(q\), with \(qH(z)\equiv z\bmod p\), on its genuine domain of size \(d=pK^{-o(1)}\). It can be chosen before \(r\). The table-energy bound
\(\sum_{c\bmod r}\#\{z:H(z)\equiv c\}^2\le d^2 K^{o(1)}/R\)
holds for typical \(r\) by counting divisors of each nonzero pair difference; the table entries are distinct. In \(\mathbb F_p\times\mathbb Z/r^2\), take the table points \(U=(z,H(z)\bmod r^2)\) and edge multiset \(E=(h,rY\bmod r^2)\). Both come from the same ordinary map \(w\mapsto(qw\bmod p,w\bmod r^2)\). Their sum has at most \(P K^{o(1)}\) possible values. Indeed the fitted \(qH\) alphabet is contained in \(K^{o(1)}\) translates of bounded signed sums of true section keys (the \(q\) CRT digits of the covering representatives contribute only that many translations). The extra native scalars \(\delta\) lie in \(S-S\); all final integers \(qH+\delta\) are divisible by \(q\), so packing with \(B\bmod q\) on each translate proves the bound.

The mixed additive energy of \(U,E\) is at least \(d^2 n^2/(P K^{o(1)})\). By Parseval, normalized by \(dn^2\), this is the following aligned square average:
\[
 \frac1r\sum_{a\bmod r}\sum_{t\bmod p}\Gamma_a(t)|\Omega(a,t)|^2
       \ge K^{-o(1)},\qquad
 \Gamma_a(t)=\frac1{pd}\sum_{c\bmod r}
   \left|\sum_{z:H(z)\equiv c(r)} e_{r^2}(aH(z))e_p(tz)\right|^2 .
\]
Grouping together the \(r\) lifts of \(a\bmod r\) into \(a+jr\bmod r^2\) gives this identity. Each \(\Gamma_a\) has total mass one and individual atoms \(\le K^{o(1)}/R\). Consequently \(RK^{-o(1)}\) distinct nonzero \(a\)'s each have \(RK^{-o(1)}\) distinct nonzero \(t\)'s with \(\Omega(a,t)\ge K^{-o(1)}\), carrying \(K^{-o(1)}\) mass under precisely the spectrum of the fitted \(q\)-axis; the sign uses \(-K/n\), a fixed-power error. More formally the thresholds may be taken with arbitrarily small exponents relative to the inherited losses. The upper bound on the number of such frequencies has exponent \(R K^{o(1)}\) by the preceding Parseval bound. This weighted alignment for genuine \(p,r\) twists and a genuine fitted table is already a consequence of the compressed sumset under the ordinary scalar homomorphism. Its derivation does not need the mutual raw coordinates of the replacements or any a priori low-frequency restriction. A new implication involving \(X\) or \(V\) would be needed to force one of the sparse raw/derivative charts excluded by the companion notes.
