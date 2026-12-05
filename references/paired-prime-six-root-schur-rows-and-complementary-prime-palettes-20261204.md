# Six-root cubic rows with many complementary primes

Private research note, 2026-12-04. Use the paired marking at fixed primes from [the four-edge calculation](two-cross-axis-derivative-labels-on-the-same-frozen-rows-20261204.md). Put \(Q=K^{4/5}\), \(m=K^{1/5+\eta}\), \(n=K^{6/5+o(1)}\), and \(L=K^{2/5+o(1)}\). Write \(D=K^{o(1)}\) for divisor factors. Exponent losses below can include \(O(\rho+\eta)\) and independently adjustable pruning losses. In lower bounds, a minus sign on a displayed exponent denotes these losses. Use a genuine fixed cubic on the injective positive tail. All edge differences have ordinary integer lifts.

## A common four-root witness survives cancellation

Choose a common good large prime \(p\), then a good small prime \(q\), then a genuine CRT anchor \(b_*\). For a near-full pool of choices of \(q\) there are \(K^{4/5-o(1)}\) qualifying complementary primes \(r\). Impose injectivity of the retained native roots modulo \(qr\) for each such pair. This additional pruning is allowed before the fixed-pair large-spectrum argument. Indeed across all \(q,r\) each pair of distinct native roots contributes \(O(1)\) times to \(qr\mid x-x'\), and there are \(O(K^2)\) root pairs. For almost all ordered prime pairs, the number of roots in repeated bins is at most \(K^{2/5+\epsilon}\). Fubini allows both selections of primes. The loss of these roots is smaller than the admissible error in the major-spectrum argument. The set and charts can depend on the pair, and the outgoing \(q\)-class of any fixed root always has at most \(m\) possible partners.

Fix \(r\) and a popular nonzero \(t\) in the paired marking theorem. It supplies at least \(K^{12/5-}\) frozen joined records. View these as a bipartite graph with the \(q\)-block witnesses on one side and the \(r\)-block witnesses on the other. Each part has size at most \(Dn\). Orient the \(q\) witness as

\[
                 d_q(x,y)-d_q(f)=rt,\qquad
                 d_q(u,v)=(F(u)-F(v))/q ,
\]

where \(f\) is a genuine ordered \(q\) edge. For an \(r\)-block \(R\) and actual root \(x\), let \(a_{R,x}\) count its joined \(q\) witnesses with this specified starting root. For fixed \(R,x,t\) one can choose \(y\) in at most \(m\) ways and recover \(f\) in \(D\) ways from its nonzero scalar difference. Cauchy gives

\[
     \sum_{R,x}a_{R,x}^2
         \ \ge\ \frac{(K^{12/5-})^2}{DnK}
         \ =\ K^{13/5-}.
\]

Keep two distinct neighbours with distinct \(y_1,y_2\). The discarded mass is \(O(D\sum a_{R,x})=O(D^3n^2)\), since a given \(y_i\) allows at most \(D\) choices of \(f_i\). Thus for the same \(r,t\) there are \(K^{13/5-}\) ordered pairs of eight-root rows sharing one complete \(r\)-block \(R\) and the actual \(q\) root \(x\). Cancelling gives the exact six-slot identity

\[
                d_q(y_2,y_1)=d_q(f_1)-d_q(f_2).
                \tag{1}
\]

The two \(y_i\) belong to one of the original anchor-dependent \(q\) classes, so their joining chord is a genuine marked edge for the same \(b_*\). The other two edges are actual marked edges for that anchor. At fixed \(q,r,t\), forgetting \(R\) costs at most \(Dn\), and after forgetting \(R\) a fixed six-slot record permits at most \(m\) possible \(x\). More explicitly there are \(K^{7/5-}\) such ordered pairs of \(q\)-block witnesses and at least \(K^{6/5-}\) different closing-chord values \(d_q(y_2,y_1)\): for fixed closing value there are \(D\) endpoint pairs, at most \(m\) possible \(x\), and \(D\) possibilities for each \(f_i\). Thus near-full closing-chord diversity holds separately at each popular shared quotient.

Now sum the decorated pairs with \(R\) retained over \(K^{2/5-}\) popular \(t\)'s and \(K^{4/5-o(1)}\) primes \(r\). This gives \(K^{19/5-}\) records for this fixed \(q,b_*\). A six-slot row in (1) determines \(y_1,y_2,f_1,f_2\) in the specified ordering. Its \(x\) has at most \(m\) choices. Each such \(x\) has \(O(1)\) prime choices since \(r\) divides the nonzero polynomial-height integer \(d_q(x,y_1)-d_q(f_1)\). Then \(t\) is fixed and \(R\) has at most \(Dn\) options. In the opposite direction, fixing this six-slot row and \(r\) gives

\[
      x\equiv y_1\pmod q,\qquad
      F(x)\equiv F(y_1)+q d_q(f_1)\pmod r .
\]

There are at most three classes for \(x\bmod r\) and hence at most three actual eligible \(x\)'s by injectivity modulo \(qr\). There are at most \(Dn^2\) possible ordinary six-slot records, by choosing two actual edges and recovering the third. The preceding caps and two applications of popularity give \(K^{12/5-}\) distinct six-slot rows, each admitting \(K^{1/5-}\) **distinct complementary primes** \(r\). For each such \(r\) there is an actual \(x\), a popular nonzero \(t\), and \(K^{6/5-}\) distinct actual \(r\)-blocks \(R\), each joined to both \(q\)-witnesses in frozen rows. The absolute constants in the losses can increase in these popularity statements. Each root \(x\) occurs for only \(O(1)\) of the primes on a given row.

## Cleaning the six roots

Any two sharing an endpoint across two different edges in (1) cost \(O(D K m^2)\) six-slot rows, since the first two chords can be fixed at that cost and the last nonzero chord is divisor-recoverable. Inside an edge equality is excluded at formation. For a coincident cross-side two-slot raw, square or cubic sum, the four indicated slots contain one or two whole edges. With two whole edges, their signed moment differences match, which costs \(Dn\) choices by nonzero square/cubic divisor recovery or \(O(\sum_{h:q\mid h}r_A(h)^2)=O(n)\) for raw differences. The third edge is scalar-recoverable in \(D\) ways. With one whole edge the other two selected endpoints have the prescribed signed difference of that moment, giving \(Dn\) choices in total by the same arguments. One of the two remaining partners costs \(m\); the cubic identity fixes the last root. All bounds are power-smaller than \(K^{12/5-}\).

The subset with total raw first defect zero may also be discarded for almost all \(q\). With the cubic equality and the common raw sum, the two raw cube sums agree after the fixed affine completion of a cubic. For a triple \(a,b,c\) in positive completed coordinates, its sum and cube sum specify the nonzero product \(3(a+b)(a+c)(b+c)\). The divisors of this bounded-height integer specify the three roots in \(D^{O(1)}\) ways. Thus there are \(D^{O(1)}K^3\) such rows in total. A row with three nonzero designated widths allows only \(O(1)\) primes \(q\) dividing them all. Markov gives \(O(K^{11/5+\epsilon})\) exceptional rows for most \(q\). Consequently all six roots in the heavy family can be taken distinct with the indicated pair guards and a nonzero raw first defect. In each decorated pair the five common vertices are exactly \(x\) and the four roots of \(R\), since both eight-root rows are individually frozen. Summing over eligible \(q\) gives at least \(K^{16/5-}\) different six-root rows.

For a fixed row, any single bounded-polynomial-height integer determined by that row and \(q,b_*\) can be divisible by at most \(O(1)\) complementary primes unless it vanishes. Therefore simultaneous reductions of a fixed integer polynomial obstruction at all of its \(K^{1/5-}\) certifying \(r\)'s would imply an exact identity. The obstruction must be independent of \(x,t,R,r\). The two marked cubic identities by themselves do not supply such an extra congruence.

## Pinning the same ordinary ternary target across primes

Each six-root row has an ordinary target

\[
               C=F(y_1)+q d_q(f_1)=F(y_2)+q d_q(f_2)\in 2S-S.
\]

For each prime in its palette one has exactly \(F(x)-C=qr t\ne0\). Fix \(C,q\). A representation \(C=F(y)+q d_q(f)\) specifies a raw class of \(y\) among at most three solutions of \(F(y)=C\bmod q\), each with at most \(m\) retained roots. Once \(y\) is fixed the nonzero scalar difference determines \(f\) in \(D\) ways. Thus there are at most \(3Dm\) such representations and at most \((3Dm)^2\) ordered six-root records at \(C,q\). Since \(|2S-S|\le K^{2+o(1)}\), popularity across the \(K^{4/5-o(1)}\) admissible \(q\)'s gives \(K^{2-}\) actual integer targets \(C\), each with \(K^{4/5-}\) primes \(q\) for which it has \(K^{2/5-}\) rich six-root records. Here \(b_*\) and \(p\) were fixed throughout.

At each such target construct a bipartite graph of ordered complementary primes, putting an edge for every \(q,r\) certified on any of these rows. It has \(K^{1-}\) edges, since every such \(q\) has \(K^{1/5-}\) distinct \(r\)'s already from one qualifying row. Attach to each edge one actual \(x\), its common frozen witnesses, and the unique \(t=(F(x)-C)/(qr)\ne0\). For a fixed \(q\), every attached \(x\) is in one of at most three retained root classes modulo \(q\), so there are at most \(3m\) choices. Each allows \(O(1)\) complementary primes as \(F(x)-C\ne0\) has polynomial height. This gives degree \(O(m)\) in the first part. The same reasoning at \(r\) gives degree \(O(m)\) in the second part. A specified \(x\) labels at most \(O(1)\) edges, since both primes must divide \(F(x)-C\). Thus one can also keep \(K^{1-}\) edges with pairwise distinct root labels at each fixed \(C\). The two parts may be taken to use disjoint prime pools by a random bipartition and a constant-factor selection.

In particular \(K^{1-}\) distinct ordinary roots at each such \(C\) have two distinct small-prime factors of \(F(x)-C\), with the genuine rich paired-cubic certificates above. Many large prime factors of a polynomial value at a varying input are compatible with its polynomial height. This provides a fixed ordinary target on which further restrictions could be tested and does not give a factor-size contradiction.

## Varying the prime scale produces actual rectangular arrays

The preceding extraction through the target graph applies for any fixed \(1/2<\alpha<1\), with

\[
 q,r\asymp K^\alpha,\qquad p\asymp K^{2-\alpha},\qquad
 m=K^{1-\alpha+\eta},\quad n=K^{2-\alpha+o(1)},\quad
 L=K^{2-2\alpha+o(1)}.
\]

Here the one-edge derivative histogram bound modulo \(q\) is omitted. Nothing in the extraction up to the target graph used that estimate or injectivity modulo \(q^2\). Retain the raw-class cap and the exact native large-axis identities from the anchor/carry/error partition. Their proofs are unchanged because \(pq\asymp K^2\). The restricted width-energy bound for typical \(q\) comes from averaging each nonzero \(h\) with weight \(r_A(h)^2\) over its \(O(1)\) prime factors in this window. The expected number of repeated-bin endpoints modulo \(qr\) is \(K^{2-2\alpha+o(1)}=o(K)\). The good output reduction modulo \(qr\) follows from the same double-prime averaging and \(qr<K^2\) by a power. All fixed-pair Fourier lower bounds use \(2\gamma+\rho<1-\alpha\), possible after shrinking the losses. At fixed \(q,r\) the frozen joint row lower bound is \(K^{6-4\alpha-}\); the largest endpoint and elementary pair-guard deletions have size \(K^{5-3\alpha+O(\eta)+o(1)}\). The total first-and-second moment deletion is \(O(Dn^2)\), via the four-vertex signed moment recovery in the original argument. The \(t=0\) bound \(D^2n^2\) also saves a power. Thus there are \(K^{2-2\alpha-}\) popular \(t\)'s supporting \(K^{4-2\alpha-}\) frozen joined rows apiece.

The cancellation count at each \(t\) gives \(K^{5-3\alpha-}\) ordered records with their common \(R\). Summing \(r,t\) gives \(K^{7-4\alpha-}\). Per six-root row the cap \(D^{O(1)}mn\) gives \(K^{4-2\alpha-}\) different rich six-root rows. The ordinary raw-sum-equal six-root exception at a typical prime costs \(K^{3-\alpha+o(1)}\) with adjustable loss, still power-smaller. Per \(C,q\) there are at most \(D^{O(1)}m^2\) rows. The same popularity argument gives \(K^{2-}\) distinct targets, each with an actual prime graph of \(K^{1-}\) edges. Its degrees are at most \(K^{1-\alpha+O(\eta)+o(1)}\) on both sides, and \(K^{1-\alpha-}\) complementary prime choices for each retained first prime.

On this graph keep the distinct-root thinning and disjoint prime pools from the preceding section. The attached \(x\)'s at a vertex \(v\) have at most three raw residue alternatives, and for the fixed anchor \(b_*\) at most \(K^{\rho+o(1)}\) carry/error alternatives per residue. Independently choose one of its occupied full classes per vertex. The expected surviving edge count is at least the previous count times \(K^{-2\rho-o(1)}/9\), so fix a choice retaining \(K^{1-}\) labelled edges. Each vertex now has a *single* full class for all its incident \(x\)'s. In particular the connecting chords between any two attached ordinary roots at the same vertex are themselves genuine marked edges, with the exact native width and scalar table increments, for that prime and the common \(b_*,p\).

For every fixed integer \(h\ge2\) with \(\alpha<h/(2h-1)\), some \(h\) distinct first primes \(q_1,\ldots,q_h\) have at least

\[
                   K^{h-(2h-1)\alpha-}
                   \tag{2}
\]

common complementary primes. Indeed with \(e\ge K^{1-}\) and at most \(O(K^\alpha)\) vertices in each part, summing \(\binom{\deg(r)}h\) gives at least \(K^{\alpha+h(1-\alpha)-}\) choices of \(r\) and \(h\) different neighbours. This follows by convexity or by discarding degrees below half the mean. Divide by \(O(K^{h\alpha})\) possible row tuples. For \(h=2,\alpha=3/5\), (2) yields \(K^{1/5-}\) distinct columns. Choosing \(\alpha\) just above \(1/2\) allows any fixed number of rows with a positive fixed column exponent.

Thus on each of \(K^{2-}\) ordinary targets one obtains an array \(x_{ir}\) of all *different actual roots*. Each row belongs to its fixed full \(q_i\)-class and each column belongs to its full \(r\)-class. Every entry satisfies the ordinary identity

\[
                   F(x_{ir})-C=q_i r t_{ir}\ne0 ,
\]

with the original frozen paired-row certificates. For \(i\ne j\) in the same column there is the further native chord identity

\[
        d_r(x_{ir},x_{jr})=q_i t_{ir}-q_j t_{jr},
\]

and across two columns of a given row one has
\(d_{q_i}(x_{ir},x_{is})=r t_{ir}-s t_{is}\).
The quotients \(t_{ir}\) may vary throughout the array.

At the original exponent \(\alpha=4/5\) a different consequence is \(K^{1-}\) edge-disjoint simple cycles of length at most ten in each pinned graph. Indeed a graph with no cycle of length at most ten and \(v\) vertices has \(O(v^{6/5})\) edges: pass to a subgraph of minimum degree at least half the average, then a breadth-first tree out to distance five has size \(\gg d^5\) if \(d\ge 2\). Repeatedly delete one short cycle. At most \(O(K^{24/25+o(1)})\) edges can be left when it stops. Each deleted cycle has at most ten edges, and distinct edges have distinct root labels. This gives closed sequences of actual roots whose adjacent native chord markings have pairwise distinct primes on each cycle, with the same \(C,p,b_*\). For a general saving, a further step would have to rule out the rich scalar certificates on the actual array or cycles. Their elementary congruences alone are consistent with CRT.

## At the square-root scale the prime grid can be fixed before the targets

The endpoint \(\alpha=1/2\) also works. The expected number of collisions of \(F(A)\bmod qr\), including the diagonal, is then \(K^{1+o(1)}\): sum the \(O(1)\) ordered pairs of prime factors of each nonzero difference \(F(x)-F(y)\), dividing by the number \(K^{1-o(1)}\) of prime pairs. At a typical \(q,r\) the histogram's squared norm is at most \(K^{1+o(1)}\) with adjustable losses. After the earlier individual \(q,r\) class-cap pruning, select one actual root per occupied output residue modulo \(qr\). Cauchy gives a set \(U_{q,r}\) of size \(K^{1-}\). Its output bins are injective and hence its raw bins are injective. The selector can be fixed independently of the external anchor.

To use the smaller \(U_{q,r}\), run the two fixed-prime Fourier partitions on \(U_{q,r}\) itself with reference sum \(f_{U_{q,r}}\). The same outgoing cubic classes, anchor, and charts restrict to it. Its eighth moment is at least \(|U_{q,r}|^8/|4S|=K^{6-}\), and its sixth moment is at most \(DK^4\). Choosing the incoming loss much smaller than the fixed large-spectrum cutoff exponent gives the original major-spectrum lower bound. In particular this step does not require that the number of deleted roots be power-smaller than \(K\). The proof uses nonnegativity of the fixed-pair product of squares, so no comparison between the Fourier sums for different prime pairs is needed. The rest of the preceding argument applies with \(m=K^{1/2+\eta}\), \(n=K^{3/2+o(1)}\), and \(L=K^{1+o(1)}\).

For each of \(K^{2-}\) true targets the graph now has \(K^{1-}\) edges between two parts of at most \(O(K^{1/2})\) prime vertices. Full-class selection, disjoint prime pools and distinct-root thinning still cost only the indicated losses. For any prescribed fixed \(h,j\ge1\), it has \(K^{(h+j)/2-}\) injective ordered copies of the complete bipartite graph \(K_{h,j}\). Indeed the complete bipartite homomorphism inequality gives at least \(v_1^hv_2^j(e/(v_1v_2))^{hj}\) maps, by two applications of Jensen, and \(v_i=K^{1/2+o(1)}\) at the exponent scale. Repeated vertices account for at most \(O_{h,j}(K^{(h+j-1)/2})\) maps. Sum the surviving copies over the targets and divide by \(O_{h,j}(K^{(h+j)/2})\) ordered prime tuples. This pins **one actual tuple of \(h+j\) distinct primes**, with the same \(b_*,p\), for which \(K^{2-}\) different ordinary targets have a complete genuine array.

At each fixed grid position \((q_i,r_k)\), \(x_{ik}(C)\) is uniquely determined by \(C\bmod q_i r_k\) within the previously fixed \(U_{q_i,r_k}\), since \(F(x_{ik})\equiv C\) there. Full vertex classes may depend on \(C\), but every array has the row and column identities derived above. Equivalently, for each fixed \(h\) there are \(h\) first primes with \(K^{1/2-}\) common columns at an individual target. A grid at a fixed target and a fixed grid across targets are distinct conclusions. None requires an extrapolation of a one-prime table or a universal comparison polynomial.

## Pinning ordinary chords and two genuine reference roots globally

The dense target graph by itself has a modular comparator. Additional ordinary witnesses can be fixed before any target or prime grid is chosen. Work at the square-root prime scale. In the bipartite graph at a popular \(q,r,t\), discard \(r\)-block vertices of degree below \(K^{3/2-\xi}\), where the cutoff loss \(\xi>0\) exceeds the incoming losses. There are at most \(Dn\) vertices, so the discard is power-smaller than the frozen edge count there. Reapply the same shared-root Cauchy argument. Each retained \(R\) now has \(K^{3/2-}\) neighbouring \(q\)-witnesses, in addition to being shared by the two particular \(q\)-witnesses that generated (1). Delete the exceptional six-root rows at the same costs as above.

The number of decorated records \((C,q,r,x,y_1,y_2,f_1,f_2,R)\) summed over \(q\) is at least \(K^{11/2-}\). The number of different contexts \((C,q,r,x)\) is at most \(K^{3+o(1)}\), since \(C\in2S-S\), \(x\in A\), and \(q,r\) are factors of \(F(x)-C\ne0\). Each context allows at most \(D^{O(1)}m^2n\) records. Indeed the \(y_i\) lie in the full class of \(x\) at \(q\); their scalar companions \(f_i\) are recovered from \(C-F(y_i)\ne0\); the \(r\)-block admits at most \(Dn\) possibilities. Popularity therefore gives \(K^{3-}\) contexts carrying \(K^{5/2-}\) decorations apiece. This bound concerns the original ordered frozen joins.

Independently sample the following actual data globally, with the left and right roles of a small prime kept separate.

* For every \(q,z\bmod q\), choose one eligible full anchor/carry/error class above \(F(u)=z\bmod q\), uniformly among the possibilities. There are \(O(K^{\rho+o(1)})\) of them, because the cubic has at most three raw residues above \(z\). Choose two ordered actual roots \(Y_{q,1}(z),Y_{q,2}(z)\) uniformly from this class with replacement.
* For each left prime \(q\) and right prime \(r\), independently choose one genuine ordered marked edge \(E_q\) and \(E_r\), respectively, from their full good single-prime marked sets at \(b_*,p\). The candidate counts are at most \(n\).

For each heavy context, first require its \(q\)-class to be chosen for \(z=C\bmod q\). Each local record then nominates \((y_1,y_2,\text{first edge of }R)\). A given nomination has at most \(D^{O(1)}\) records: \(C,y_i\) specify the \(f_i\) in divisor multiplicity, and the specified \(r\)-edge and \(F(x)-C\) recover the second edge of \(R\) similarly. There are at most \(m^2n\) possible nominations, and the choices above hit any specified one with probability at least \(1/(m^2n)\) conditional on the class. For each successful nomination choose one contributing \(R\). Its frozen neighbour set has \(K^{3/2-}\) elements, and at most \(D\) of these have the same specified first \(q\)-edge (the other is recovered from the shift). Thus the independent \(E_q\) has probability at least \(K^{-O(\xi+\rho+\eta)-o(1)}\) of starting an additional frozen \(q\)-witness joined to that very \(R\). In total every heavy context survives with a probability of this order, with the constants in the losses rebudgeted. By expectation, one assignment of all reference roots and all reference edges therefore works on \(K^{3-}\) distinct contexts.

The previous target-graph and fixed-grid counting applies to these contexts. For each fixed \(h,j\) it gives one grid of primes and \(K^{2-}\) distinct ordinary targets \(C\). Every cell is accompanied by the following simultaneous data.

1. The two source roots \(Y_{q,1}(C\bmod q),Y_{q,2}(C\bmod q)\) depend only on the first prime and its single residue of \(C\). The integer \(C-F(Y_{q,i})\) is the output of an actual signed \(q\)-edge \(f_i\). The two eight-root rows in (1) are frozen and share \(x\) and the whole actual \(r\)-block \(R\), whose first edge is the preselected \(E_r\).
2. There is another frozen join to the *same* \(R\) whose first \(q\)-edge is \(E_q\). Put \(V_q=F(E_q^+)-F(E_q^-)\), and likewise \(V_r\). The respective second ordinary chords \(U_q,U_r\) satisfy

\[
 F(x)-C = V_q-U_q=V_r-U_r,\qquad U_q-U_r=V_q-V_r .
\]

Here both reference chords and their endpoint pairs are independent of \(C,x\) and the opposite prime. The other two chords are actual marked pairs of the stated flavour; the resulting eight-root row with both reference edges is genuine and frozen. For fixed \(C,q\), only \(D^{O(1)}\) possibilities for \((f_1,f_2)\) remain. One may choose a single pair for all retained columns at this vertex and target with only a divisor loss by choosing one such pair uniformly per \(C,q\) and retaining the contexts where it works.

Consequently each fixed cell of the grid has \(K^{1-}\) different values \(F(x)-C\): for a specified value there are at most \(K\) choices of \(x,C\). The two fixed ordinary translated prime-edge sets meet at that many physical values, with a frozen join using the same reference endpoints. At one fixed \(q,r\) elementary congruences permit this exponent, since \(U_q\bmod r\) and \(U_r\bmod q\) are fixed by their respective reference edges. A further argument would need to use the coherence across cells or the moving witnesses. A separate multiple-prime Fourier extraction is available in [the common-jump argument](multi-prime-common-jumps-with-uniform-frozen-joins-20261204.md).

## One more ordinary shift across two fixed cells

For the following version impose two further cleanups on the original frozen join graph *before* the global pinning. At each prime remove native edges with raw width admitting more than \(K^\epsilon\) actual representations. Restricted width second moment bounds exclude at most \(nK^{-\epsilon+o(1)}\) such edges per prime. At fixed \(t\), at most \(D^2n\) joined rows contain a specified edge. In addition exclude joins where an endpoint of either \(q\)-edge and an endpoint of either \(r\)-edge have a raw sum or signed raw difference of multiplicity above \(K^\epsilon\). For either statistic the total number of ordered pairs with such a label is at most \(K^{2-\epsilon+o(1)}\) by raw fourth energy. Given its two endpoints, the two marked edges containing them have at most \(m^2\) options. The fixed \(t\) recovers their partners in \(D^2\) ways. At \(\alpha=1/2\) each of these exclusions costs at most \(K^{3-\epsilon+O(\eta)+o(1)}\) per \(t\), power-smaller than the retained \(K^{3-}\) joins after tuning the losses. The same deletion applies to the additional \(q\)-witness with \(E_q\), since it was chosen from this cleaned graph.

First impose a six-root condition at the target before fixing the prime grid. For target \(C\) and any small prime \(v\) in a given role discard \(C+V_v\in S\). For each \(v\) there are at most \(K\) such \(C\); there are at most \(O(K^{1/2})\) opposite primes per \(C,v\), so this discards at most \(K^{2+o(1)}\) contexts, below \(K^{3-}\). Write the returning \(v\)-edge at a cell as \((a,b)\) in the orientation giving

\[
                  F(x)+F(a)-F(b)=C+V_v .
\]

At fixed \(C,v\), each root in a specified slot of the triple \((x,a,b)\) occurs for at most \(D^{O(1)}\) different incident edges of the target graph. Fixing \(x\) recovers its nonzero chord and allows \(O(1)\) opposite prime divisors of \(F(x)-C\). Fixing \(a\) recovers \(F(x)-F(b)=C+V_v-F(a)\ne0\). Fixing \(b\) uses the binary cubic sum bound instead. For the **right-hand \(r\)-side used here**, \(x\) already differs from both returning endpoints without this extra bound, because \(x\) lies on one of the two \(q\)-witnesses joined in a frozen row to their common \(R\). All three entries on this side are distinct. No assertion about \(x=a\) on the extra left-hand witness is needed.

For two incident cells in the same right column, compare their triples as a six-slot cubic equality. The number of ordered cell pairs sharing a vertex or violating any cross two-slot equality for raw, square, or cubic values is at most \(K^{\epsilon+o(1)}\) times the number of incident cells. For a \(3+1\) split of selected slots apply single-root recovery, interchanging the two triples when counting the opposite split. For a \(2+2\) split the fixed signed two-root observation specifies a raw pair in at most \(K^\epsilon\) ways, or a square/cubic pair in \(D\) ways. In the raw case a two-root observation inside the returning edge is a signed difference, covered by native width pruning; an observation involving \(x\) was covered by the cross-block pruning. Each recovered endpoint occurs in only divisor-many contexts as above. A zero raw first discrepancy between the triples costs \(D^{O(1)}\) further cells: on affine-completed cubic coordinates use the fixed sum and fixed cube sum of \(x,a,-b\) and factor the three nonzero pair sums. Here \(x\ne b\), \(a\ne b\) and \(x+a>0\) on the completed positive tail. Distinct cells with the same \(x\) have already been discarded in the target graph. For each target, these costs summed over ordered adjacent edge pairs are power-smaller than the \(K^{3/2-}\) two-row, one-column copies. They preserve dense grid averaging. Equivalently the \(1+3\) split can be counted in aggregate with the order of the two incident cells reversed.

Choose a fixed two-row one-column prime grid \((q_1,q_2,r)\) with these six-root guards and \(K^{2-}\) supported targets. Also require \(|B\bmod P|\ge K^{3/2-o(1)}\) for \(P=q_1q_2r\). The usual polynomial-height three-prime averaging makes failures a power-small fraction of all tuples at any fixed slack. They can be discarded before dividing the total copy count to pin the grid. Let \(\mathcal C\) be its target family. At each occupied \(P\) residue, both cell roots \(x_1,x_2\) are constant because of the output-injective \(q_i r\) selectors. Every target difference inside such a residue lies in

\[
      Z=(\mathcal C-\mathcal C)\cap P\mathbb Z,\qquad
      |Z|\le K^{1/2+o(1)} .
\]

This follows by packing against \(B\bmod P\). Each residue has at most \(K^{1/2+o(1)}\) targets by the same difference bound. Cauchy over at most \(O(K^{3/2})\) residues gives \(K^{5/2-}\) ordered same-residue target pairs. The zero difference costs only \(|\mathcal C|\).

Fix one cell \((q_i,r)\). For targets in any one residue their returning mixed record consists of the \(q_i\)- and \(r\)-chords with outputs \(U_q(C), U_r(C)\). The associated two graphs of possible actual ordered chords have incident degree at most two. For the \(q_i\)-graph, \(U_q(C)\equiv V_{q_i}\bmod r\) while the two endpoints have equal raw and hence scalar residue modulo \(q_i\). Fixing an endpoint in either specified position therefore specifies the partner's scalar residue modulo \(q_i r\), and \(U_{q_i,r}\) has at most one eligible root above it. The orientations cost at most two. The proof for the \(r\)-graph uses the two primes in the opposite order. In particular, at a fixed residue of \(P\) any designated endpoint occurs for at most two targets in the given cell and role: the edge sets its output, and \(x_i\) is fixed.

Two mixed records at \(C,C'\) in one \(P\) residue give a new four-versus-four scalar equality, because their mixed defects equal \(V_{q_i}-V_r\). Its cross-target repeated vertices cost \(O(1)\) choices of \(C'\) per \(C\). For a cross two-slot guard split the four indicated slots between the two records. A \(4+0\) or \(0+4\) split is already forbidden by the original frozen join containing the two reference chords. A \(3+1\) split fixes one true root and hence costs \(O(1)\) choices, and the reverse split is counted after interchanging the targets. A \(2+2\) split fixes a signed two-root observation; the same pretrimmed raw pair multiplicities and square/cubic divisor bounds as above give at most \(K^{\epsilon+o(1)}\) choices. In particular when the two observed endpoints lie in one chord the raw observation is a signed difference. The distinct roots within each record make any signed difference of square or cubic values nonzero. Finally simultaneous equality of the two total raw moments, together with the cubic identity, specifies all three signed power sums of the four distinct roots at \(C'\). The four-root rational-function recovery in the fixed-pair calculation gives \(D^{O(1)}\) possibilities. There are therefore at most \(K^{2+\epsilon+o(1)}\) bad ordered target pairs over all residues and both cells. One can additionally enforce that the two right-column six-root rows, at \(C\) and \(C'\), share only \(x_1,x_2\): each additional cross-target single-endpoint coincidence between the two cells costs \(O(1)\) choices within the residue by the bounded-degree argument, also when the two cells differ.

There are \(K^{1/2-}\) different nonzero ordinary \(\Delta\in P\mathbb Z\), each permitting \(K^{2-}\) surviving ordered targets \(C,C+\Delta\). Pin any popular such \(\Delta\). In each fixed cell the four actual chords

\[
      U_q(C),\quad U_r(C),\quad U_q(C)+\Delta,\quad U_r(C)+\Delta
\]

form a frozen eight-root row with the two prescribed ordinary scalar differences \(\Delta\) and \(V_{q_i}-V_r\). There are \(K^{1-}\) different values of the initial scalar in each cell. Across the two cells in the same column the other displacement

\[
         \eta=U_{r,1}(C)-U_{r,2}(C)=F(x_2)-F(x_1)
\]

is an actual native \(r\)-chord and has the same value at \(C+\Delta\). A specified nonzero \(\eta\) determines its ordered \(x_2,x_1\) up to \(D\), and these roots specify the whole \(P\) residue. Hence \(K^{3/2-}\) different \(\eta\)'s occur, with \(K^{1/2-}\) different starting targets per popular such \(\eta\) (up to adjusting the losses). These give translated scalar rectangles on four genuine \(r\)-chords with the *same* \(\Delta\) and this native other displacement. The two genuine six-root identities share their first pair of roots \(x_1,x_2\); the two adjacent mixed eight-root joins and their fixed ordinary shifts all hold on the same targets.

## Two different ordinary directions on the same four true targets

For the left-hand sibling six-root guard, strengthen the extra \(q\)-witness selection. Initially remove self/ambient roots \(x\) having more than \(K^{1-\epsilon/2}\) possible partners \(u\) for which one of \(x+u,x-u\) has representation count exceeding \(K^\epsilon\). There are \(O(K^{1-\epsilon/2+o(1)})\) such roots by the heavy-pair estimate. This can be done before all prime choices. For each decorated shared \(R,x\) require both endpoints of the returning \(q\)-edge of its extra witness to differ from \(x\) and avoid these rare raw partners. At most \(O(Dm(1+K^{1-\epsilon/2}))\) neighbouring \(q\)-witnesses fail, since an endpoint determines at most \(m\) edges and the other \(q\)-edge is recovered in \(D\) ways. This is power-smaller than \(n=K^{3/2+o(1)}\) after budgeting \(\eta\). Choose the light-degree threshold for \(R\) and all incoming losses below that saving. The global \(E_q\) pin still succeeds with the preceding probability. The three-root records \((x,a,b)\) formed on the left with the extra returning \(q\)-edge now have three distinct vertices and all required pair-multiplicity bounds. The same six-slot sibling deletion therefore works on each left row as well as each right column.

In the target graph, once the reference edges are pinned, remove all pairs \((q,r)\) for which \(q\mid V_r\) or \(r\mid V_q\). Each nonzero fixed \(V_v\) has only \(O(1)\) such prime divisors, so the graph loses at most \(O(K^{1/2+o(1)})\) prime edges at each \(C\). To require all sibling six-root guards on a two-by-two grid, count bad three-vertex stars then allow an arbitrary fourth prime at cost \(O(K^{1/2})\). At most \(K^{1+\epsilon+o(1)}\) stars at a fixed target violate a guard, compared with \(K^{2-}\) full grid copies. Thus this deletion saves a power. Choose one grid \((q_1,q_2;r_1,r_2)\) with \(K^{2-}\) surviving ordinary targets and set \(P_4=q_1q_2r_1r_2\). Require \(|B\bmod P_4|=K^{2-o(1)}\) and the corresponding near-full reductions at all its three-prime divisors. As before the nonqualifying tuples with any specified fixed slack are power-sparse by divisor averaging and can be removed before pinning the grid.

Select one ordinary target per occupied \(P_4\)-residue. This retains \(K^{2-}\) targets since the multiplicity is at most \(|(\mathcal C-\mathcal C)\cap P_4\mathbb Z|=K^{o(1)}\) by packing. There are \(K^{1-}\) fixed \((q_1,r_1)\)-residue bins containing \(K^{1-}\) of the retained targets apiece. In each such bin view the labels as a subset of the \(q_2\times r_2\) grid and take their actual integer target lifts \(c(a,b)\). The number of full grid rectangles is \(K^{2-}\) by box Cauchy. Pin one incident corner \((a_0,b_0)\) on \(K^{1-}\) such rectangles. The values

\[
 c(a,b)-c(a,b_0)-c(a_0,b)+c(a_0,b_0)
                  \in (2\mathcal C-2\mathcal C)\cap P_4\mathbb Z
\]

range over at most \(K^{o(1)}\) ordinary integers. Pin one value within the bin. The surviving \(K^{1-}\) cells have a true lift of the form \(A(a)+B(b)+c_*\); another application of box Cauchy gives \(K^{2-}\) true scalar rectangles per bin, retaining only distinct rows and columns. There are consequently \(K^{3-}\) ordered rectangles in the target set:

\[
  C,\quad C+d,\quad C+e,\quad C+d+e,\qquad
  q_1q_2r_1\mid d,\quad q_1r_1r_2\mid e,\quad
  r_2\nmid d,\quad q_2\nmid e .
\]

Here \(d\) changes the \(r_2\)-coordinate and \(e\) changes the \(q_2\)-coordinate. Each ordinary direction set has size \(K^{1/2+o(1)}\) by three-prime packing. Thus \(K^{1-}\) ordered direction pairs each give \(K^{2-}\) starting targets after popularity. Pin any qualifying pair.

The \((q_1,r_1)\) native root \(x_{11}\) is constant on all four corners. The two column roots \(x_{11},x_{21}\) remain fixed along \(d\), and the two row roots \(x_{11},x_{12}\) remain fixed along \(e\). At the central cell the two returning-chord values produce all eight values

\[
       z+\{0,d\}+\{0,e\}+\{0,H\},
                     \qquad H=V_{q_1}-V_{r_1},
\]

with the two \(H\)-layers realized by the two prime markings. Here \(H\) is a unit modulo both \(q_1\) and \(r_1\). Every coefficient relation \(a d+b e+c H=0\) with \(\max(|a|,|b|,|c|)<\min(q_1,q_2,r_1,r_2)\) is trivial: reduce first modulo \(q_1\), then modulo \(q_2\), then modulo \(r_2\). In particular all eight scalar values are distinct and the three fixed directions remain independent for all coefficient sizes below the smallest prime. The result produces corners of side length two; it does not assert that the whole long arithmetic progression in these directions belongs to the chord sets.

The mixed eight-root temporal joins can be kept frozen between every two of the four temporal corners at the central cell. Indeed for each central \((q_1,r_1)\)-residue, \(x_{11}\) is fixed and the bounded-degree, pair-recovery and three-moment arguments above still apply. There are at most \(K^{2+\epsilon+o(1)}\) bad ordered target pairs over all such residues. An assigned pair of temporal vertices has at most \(K^{1/2+o(1)}\) completions to one of the rectangles (specify the other direction for adjacent vertices; for opposite vertices its sum or difference is fixed). This deletes at most \(K^{5/2+\epsilon+o(1)}\) rectangles. The same deletion applies to prescribed temporal pairs in any other cell whose root remains fixed in that direction. Across \(d\) the two cleaned right-column six-root rows may be required to share precisely \(x_{11},x_{21}\); across \(e\) the left-row rows may share precisely \(x_{11},x_{12}\). Any further shared endpoint again specifies a returning edge and therefore at most constantly many targets in that fixed-root bin. Retain these deletions before the direction-pair popularity. At the selected directions at least \(K^{1-}\) different central base values \(z\) occur, since any specified \(z\) and \(x_{11}\) fix \(C\). Thus the same ordinary directions occur on a family of actual, jointly certified fixed-prime cubes. The present argument gives their abundance and guards; no upper bound for them below this exponent is proved.

## Independent scalar check

Write \(D_q\) for the set of nonzero signed normalized differences of genuine \(q\)-edges at the fixed anchor. It has \(K^{6/5-}\) members by the Cauchy lower bound on class edges and divisor recovery. For any fixed signed sumset of \(D_q\), multiplication by \(q\) places that set inside a fixed signed sumset of \(B=2F(A)\), up to an irrelevant translation. Packing against representatives of \(B\bmod q\) gives an upper bound \(K^{6/5+o(1)}\). For a root \(x\), its outgoing star \(S_x\) lies in \(D_q\). The sum of the difference multiplicities \(r_{D_q-D_q}(u-v)\) over \(u,v\in S_x\) is at least \(|D_q|^2|S_x|^2/|D_q+S_x|\) by Cauchy. The diagonal contributes \(|D_q||S_x|\). Each nonzero \(u-v\) is itself a genuine edge value, arising from at most \(Dm\) choices of the ordered leaves and the common centre. Using \(\sum_x |S_x|^2\ge(\sum_x|S_x|)^2/K\), the number of Schur triples in \(D_q\) is at least \(K^{12/5-}\). This direct proof gives the same six-root exponent. The repeated complementary-prime certificates above use the actual joined frozen rows.

## Injecting the ordinary common quotients into another field

For any fixed \(h,l\), the set \(hT-lT\), where \(T=((B-B)\cap qr\mathbb Z)/(qr)\), has size at most \(K^{2/5+o(1)}\) by packing against \(B\bmod qr\). The same bound holds for its difference set. These sets are independent of \(p,b_*\). All of their nonzero members have polynomial height. Among primes in any fresh window of size \(K^\beta\), \(\beta>2/5\), at most \(O(K^{2/5+o(1)})\) primes divide even one such difference. Almost every large prime \(p\asymp K^{6/5}\) thus embeds the complete fixed-order sumset without a collision, with exceptional proportion \(K^{-4/5+o(1)}\). Fubini permits this for most triples together with their original chart conditions. At a fresh testing prime the map preserves and reflects every additive equality on \(T\) of the corresponding bounded length.

For fixed \(q\), use all its raw \(q\)-edges before any \(p,b_*\)-dependent restrictions. Their ordinary normalized scalar differences have divisor-bounded multiplicity, while their widths have squared multiplicity \(K^{6/5+o(1)}\) by good-prime selection. Across \(p\asymp K^{6/5}\), the usual prime-divisor averaging gives \(K^{6/5+o(1)}\) as an upper bound for each histogram's squared multiplicity modulo \(p\), for almost all pairs. The bound descends to the marked subfamilies. Heavy \(p\)-residues containing more than \(K^\epsilon\) occurrences account for at most \(K^{6/5-\epsilon+o(1)}\) edges after budgeting losses. At fixed \(q,r\), each excluded edge accounts for at most \(D^2nL\) joined eight-root rows, since the shared \(t\) determines the other same-prime edge in \(D\) ways and the opposite block has at most \(Dn\) witnesses. Thus these exclusions preserve a near-full intersection count on typical triples.

At each popular \(t\), specifying one actual \(q\)-edge and one actual \(r\)-edge leaves at most \(D^2\) completions. In particular, given \(t,q,r,b_*\), any arbitrary relation between the two start residues modulo \(q,r\) of size \(J\) covers at most \(D^2m^4J\) rows. One may choose either edge from each side. A relation of size \(J\le K^{8/5-\delta}\) has power-small coverage amongst the \(K^{12/5-}\) rows at that \(t\), including the incidence relation of residues occupied by a common actual root, which has at most \(K\) entries. The argument also works for the two normalized raw widths modulo \(p\) or the two normalized scalar differences modulo \(p\), after the just-described trimming: a joint mask of size \(J\) then costs \(D^2K^{2\epsilon}J\). These are necessary dispersion bounds on the original eight-root population. An automatically satisfied relation with this sparsity, or an extra six-root congruence for the entire complementary-prime palette, would still be needed to deduce a general fixed power saving.
