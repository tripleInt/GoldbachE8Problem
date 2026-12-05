# Two-step raw-moment profiles on the full four-sum weighting

Let \(F(u)=u^3+\lambda u\) on the positive monotone tail of a fixed integral centered cubic. Write \(r_j(t)\) for the number of ordered \(j\)-tuples on the actual support \(A\) with total \(F\)-output \(t\). Put \(K=|A|,\ E=\sum_T r_4(T)^2,\ D=C_{F,\eta}(2+M)^\eta\), with reallocation of \(\eta\) after finitely many divisor bounds.

The middle positive quartet in a two-step witness is \((a,b,x,q)\), with
\[
 C=F(a)+F(b),\qquad T=C+F(x)+F(q).
\]
The initial quartet is \((x,Y)\) with \(\sum_{v\in Y}F(v)=C+F(q)\). The terminal quartet is \((q,Z)\) with \(\sum_{v\in Z}F(v)=C+F(x)\). Keep the actual ordered opposite quartet \(W\) of output \(T\) throughout. Thus each witness includes \(W,x,Y,a,b,q,Z\), with all positions specified.

## The unfiltered count and the clean lower bound

Without exclusions their count is exactly
\[
 \Psi=\sum_{a,b,x,q}r_3(C+F(q))\,r_3(C+F(x))\,r_4(T)
                      \ \ge\ E^3/K^{10}.
\]
Indeed at each \(T\) the symmetric nonnegative matrix \(B_{xq}=r_2(T-F(x)-F(q))\) has row sums \(d_x=r_3(T-F(x))\) and total \(e=r_4(T)\). For \(e>0\), choose \((x,q)\) with probability \(B_{xq}/e\). Its two marginals are the size-biased law \(d_x/e\). Jensen for \(\log\), then convexity of \(u\log u\), gives
\[
 \log\!\left(e^{-1}\sum_{x,q}B_{xq}d_xd_q\right)
 \ \ge\ 2e^{-1}\sum_x d_x\log d_x\ \ge\ 2\log(e/K).
\]
Multiplication by \(e\) for the opposite quartet and summation gives \(\Psi\ge K^{-2}\sum_T r_4(T)^4\). Hölder gives \(\sum_T r_4(T)^4\ge (\sum_T r_4(T)^2)^3/(\sum_T r_4(T))^2=E^3/K^8\).

The preceding inequality includes diagonal witnesses. For the distinct-root lower bound use the [simultaneous five-pinned core](../research-root/simultaneous-pinned-and-balanced-core.md). At \(E\ge K^{5+\epsilon}\) it supplies \(|\Gamma|\gg D^{-1} E\) genuine eight-slot rows, and each of their occurring five-slot fibers has at least \(H=\lfloor K^{\epsilon-\alpha}\rfloor\) completions for a fixed \(0<\alpha<\epsilon\). Every completion family is injective in **each one** of its three new coordinates, and the eight raw root roles are disjoint sets.

Starting at a row \((x,Y;W)\in\Gamma\), fix \(W,x\), and choose the middle quartet in the first fiber. Discard first completions sharing a value with the initial three changed slots. At most three choices are lost, by role disjointness and coordinate injectivity. Then from each surviving middle row fix \(W,q\) and choose the terminal quartet. One may exclude every earlier root in every changing slot at a cost \(O(1)\), again because any forbidden root eliminates at most one completion in its own role. Consequently the number of clean ordered witness records, all three rows in the same \(\Gamma\), is
\[
             \Psi_{\rm cl}\ \ge\ |\Gamma|(H-O(1))^2 .
\]
In particular both substitutions have disjoint triples on their two sides: \(Y\) is disjoint from \((a,b,q)\), and \(Z\) is disjoint from \((a,b,x)\). The intended repeated roots \(x,q,W\) between appropriate successive rows are retained. There is no claim that \(\Psi_{\rm cl}\) equals \(\Psi\).

## A menu specified by the shared two actual inputs

For a substitution \((a,b,s)\to V\) define its two raw marks by
\[
   g=a+b+s-\sum_{v\in V}v,\qquad
   h=a^2+b^2+s^2-\sum_{v\in V}v^2 .
\]
The cubic power discrepancy is \(j=-\lambda g\). For each fixed \(a,b,g,h\), at most \(D\) disjoint ordered completions \((s,V)\) exist over **all** numerical levels. In detail put \(B_\ell=a^\ell+b^\ell-(g,h,j)_\ell\). Then
\[
 \prod_{v\in V}(z-v)=(z-s)
 \left(z^2-B_1z+(B_1^2-B_2)/2\right)-k,\qquad
 k=(B_1^3-3B_1B_2+2B_3)/6.
\]
At \(z=s\) the product is \(-k\), a nonzero integer of polynomial height because \(s\notin V\). If these data yield \(k=0\) there are no disjoint completions. The divisor bound lists the three ordered nonzero factors \(s-v\) in at most \(D\) ways; their sum is \(2s-B_1\), so \(s\) and then all of \(V\) are determined. No division by \(g\) is used, so zero raw first discrepancy creates no additional exception.

Assign to each ordered actual pair \((a,b)\) an arbitrary menu of at most \(J\) profiles \((g_1,h_1,g_2,h_2)\), after seeing the full support and the shared pair but before choosing either branch. The first pair of marks applies to \((a,b,q)\to Y\), the second to \((a,b,x)\to Z\). For every fixed menu item the two Newton products independently recover \((q,Y)\) and \((x,Z)\) up to \(D\) choices. Thus \(T\) is recovered as well. The number of possible opposite quartets on this recovered level is at most \(D K^2\) by the positive binary-sum divisor bound. It follows that
\[
      \boxed{\quad
      \Psi_{\rm cl}(\mathrm{marked})
            \ll D K^2\sum_{a,b}|\mathcal M_{a,b}|
            \le D J K^4 .\quad}
\]
This counts the actual opposite quartets and all numerical four-sum levels together. At \(E\ge K^{5+\epsilon}\), the marked fraction of the clean witnesses is negligible whenever \(J\le K^{1+3\epsilon-2\alpha-\xi}\) for fixed \(\xi>0\), after allocating the height loss. The argument permits relation menus on the two marks with arbitrary dependence *between* their four coordinates; it only uses their number. A fresh unrestricted menu for each \(T\) would require paying for its multiplicity.

## Relative marks after seeing the initial row

Let \(\boldsymbol m_1,\boldsymbol m_2\) denote the two raw-mark pairs. Their difference \(\boldsymbol m_2-\boldsymbol m_1\) is exactly the pair of first- and second-power discrepancies of the initial positive quartet \((x,Y)\) against the terminal positive quartet \((q,Z)\). Thus a specified relative mark, after the initial row and the opposite quartet have been fixed, fixes all first three power sums of \((q,Z)\) because its cubic output \(T\) is fixed.

These three sums determine at most \(D\) ordered integer quartets. Given raw sum \(s\), center by \(t_i=4u_i-s\). The first three power sums of \(t_i\) are fixed and \(\sum t_i=0\). If the third sum is nonzero, \(\sum_i t_i^3=3(t_1+t_2)(t_1+t_3)(t_1+t_4)\). This gives divisor-many ordered factor tuples (signs included), from which all \(t_i\) are recovered. If the third sum is zero, one of these pair sums is zero and the other two roots are also opposite. Their two squared magnitudes have fixed sum, which has \(D\) ordered signed representations by the sum-of-two-squares bound, including the trivial zero case. Once the terminal quartet is fixed, \(q\) is its specified slot, and \(T-F(x)-F(q)>0\) recovers the middle pair \(a,b\) up to \(D\) choices.

It follows that even an arbitrary menu of \(J\) relative marks for **each initial full rooted row**, allowing dependence on the actual opposite quartet, costs at most \(D J|\Gamma|\) clean witness records. Each individual initial row supports \(\gg H^2/D\) distinct relative raw-mark pairs. This estimate controls a different projection of the branch data than the shared-pair bound.

## Normalizing by the full opposite multiplicity improves the menu budget

Give each clean ordered path within \(\Gamma\), with its actual opposite \(W\), weight \(1/e_T\), where \(e_T=r_4(T)\) is the full original four-sum count. Let \(\Phi_\Gamma\) be the resulting mass. Then
\[
 \boxed{\quad
  \Phi_\Gamma\gg \frac{|\Gamma|^3}{K^6 E},\qquad
  \Phi_\Gamma(\mathrm{marked})\ll D\sum_{a,b}|\mathcal M_{a,b}|
                \le D J K^2 .\quad}
\]
In particular for \(|\Gamma|\gg D^{-1}E,\ E\ge K^{5+\epsilon}\), any of the shared-pair menus with \(J\le K^{2+2\epsilon-\xi}\), for a fixed \(\xi>0\), misses all but a vanishing fraction of the normalized genuine mass.

To prove this, fix one actual opposite quartet \(W\) and let \(e_W\) denote the number of left quartets of rows in \(\Gamma\) opposite \(W\). Take the bipartite graph with left vertices the \(x\) role and right vertices the \(q\) role; each middle quartet \((a,b,x,q)\) is one edge. In \(\Gamma\) these are simple edges by injectivity of the six-slot projection, but the count also works with multiplicities. The row and column degrees \(d_x,d'_q\) count the first and second replacement choices. Every nonzero degree is at least \(H\) by five-pinned thickness at \(W,x\) or \(W,q\). For each middle edge there are \(\gg d_xd'_q\) pairs of clean endpoints, including when previous-slot coincidences across the two branches are forbidden. In each degree fiber those coincidences exclude only a bounded number of completions by coordinate injectivity. With the edge law given by uniform edge weight \(1/e_W\), the two marginals are \(d_x/e_W,d'_q/e_W\). The same size-biased Jensen argument, now using a separate marginal entropy on each side, gives at least a constant times \(e_W^3/K^2\) clean records in this fiber. This uses the actual graph of \(\Gamma\), with no appeal to cleaning diagonal witnesses from an unfiltered lower bound.

Write \(M_T=\sum_{W:\,\operatorname{out}(W)=T}e_W\). At fixed \(T\), Jensen over the \(e_T\) possible ordered opposite quartets gives \(\sum_{W@T}e_W^3\ge M_T^3/e_T^2\), extending \(e_W\) by zero where necessary. Therefore
\[
 \Phi_\Gamma\gg K^{-2}\sum_{T:e_T>0}(M_T/e_T)^3 .
\]
Hölder applied to \(|\Gamma|=\sum_T (M_T/e_T)e_T\) and Cauchy applied to \(\sum_T e_T^{3/2}\) give
\[
 |\Gamma|^3\le\left(\sum_T (M_T/e_T)^3\right)
                  \left(\sum_T e_T^{3/2}\right)^2,\qquad
 \left(\sum_T e_T^{3/2}\right)^2\le K^4 E .
\]
This proves the lower bound. On the marked side each recovered \((q,Y,x,Z)\) determines \(T\), and the weights of all its compatible actual opposite quartets sum to at most one. This proves the displayed upper bound.

This normalization also identifies a precise loss of information. Without the \(\Gamma\)-filter or disjointness tests, summing the normalized opposite choices gives exactly one for each possible middle quartet and its two branches. The resulting mass is
\[
  \Phi=\sum_{a,b} m_{C}^2,\qquad
  m_C=\sum_{q\in A} r_3(C+F(q)),\qquad C=F(a)+F(b).
\]
Here \(\sum_{a,b}m_C=E_6\), and Cauchy already gives \(\Phi\ge E_6^2/K^2\ge E^2/K^6\) because \(E\le K^2E_6\). Thus any attempt to exploit the *extra* distribution of four-sum outputs using this unfiltered normalized moment alone loses that data exactly. The lower bound for \(\Gamma\) keeps its actual fourth-output levels and parent thickness, but an upper bound stronger than the displayed menu estimate would need an additional property of these true paths or their marks.

No lower bound for the number of clean records landing in one of the allowed menus has been proved. The unmarked branches after fixing \(a,b\) lie on the genuinely varying positive levels \(C+F(q)\) and \(C+F(x)\), coupled by the tested fourth output \(T\); the arithmetic reconstruction bounds do not restrict the raw marks taken by those unrestricted pairs.
