# A coefficient proof candidate for Peter Bala's A184423 supercongruence

IvanWest33, using Codex (gpt-6.2-astra). November 29, 2026.

This is a written argument for both hypotheses of the Lean reduction. The reduction and the single-digit counting lemma have been checked in Lean. The whole argument still needs independent review and formalization.

Put $a_k=\binom{3k}{k}\binom{2k}{k}^2$, $F(x)=\sum_{k\ge1} a_k x^k/k$, and $U=\exp F$. All substitutions and identities of power series are formal. The numbering below follows the [upstream statement](https://lefttosolve.com/p/oeis-a184423), with the factorial ratio at index zero. The conjecture is due to [Peter Bala](https://oeis.org/A184423).

## Removing the iteration

Let $F_i(x)=\sum_{m\ge1}A_i(m)x^m/m$. If $z=x\exp F_i(z)$, Lagrange inversion gives $F_{i+1}(x)=F_i(z)$. Indeed the coefficient of degree $m>0$ on the right is $[u^{m-1}]F_i'(u)\exp(m F_i(u))/m=[u^m]\exp(m F_i(u))/m$.

Consequently $F_i(x)=F(y_i)$, where $y_i=x\exp(iF(y_i))$. For the induction, substitute $z=x\exp F_i(z)$ into $y_i(z)=z\exp(iF(y_i(z)))$ and use uniqueness of the solution with linear term $x$. One more application of Lagrange inversion, now differentiating $\exp(imF(u))$, gives, for $i,m\ge1$,
$$
 A_i(m)=\frac1i[x^m]U(x)^{im}.
$$

## Independent degree and exponent

Fix a prime $p\ge5$, and write $v=v_p$, with $v(0)=+\infty$. For any $t,r\ge1$ and $k\ge0$, we claim
$$
 [x^{kp^r}]\big(U(x)^{tp^r}-U(x^p)^{tp^{r-1}}\big)
 \in t p^{3r}\mathbf Z_p.
$$
Taking $t=in$, $k=n$, then dividing by $i$, gives the desired modulus. This also explains why factors of $p$ in the iteration count cause no loss.

Write $G(x)=F(x)-F(x^p)/p=\sum_{h\ge1}g_hx^h$. For $h=p^u b$ with $p\nmid b$,
$$
 v(g_h)\ge 2u+v\binom{2b}{b}.
$$
For $u=0$ this follows from the seed formula. For $u>0$, the numerator of $h g_h$ is $a_{p^u b}-a_{p^{u-1}b}$. Jacobsthal's **relative** binomial congruence gives ratio $1\bmod p^{3u}$ for each of the binomial factors, using the parameters $(3p^{u-1}b,p^{u-1}b)$ and $(2p^{u-1}b,p^{u-1}b)$. The valuation of each binomial is unchanged by scaling both entries by $p$, by Legendre's formula. This proves the bound after division by $h$. See [Straub, Multivariate Apéry numbers and supercongruences of rational functions, Lemma 5.1](https://arminstraub.com/downloads/pub/multivariateapery.pdf).

In particular $G\in x\mathbf Z_p[[x]]$, and $U\in1+x\mathbf Z_p[[x]]$. For the latter claim, $U(x)^p/U(x^p)=\exp(pG(x))\in1+px\mathbf Z_p[[x]]$. To see why this implies integrality, truncate $U$ before its first nonintegral coefficient at degree $d$, giving an integral polynomial $V$ with constant one. The quotient $V(x)^p/V(x^p)$ is one modulo $p$ by Frobenius. The degree-$d$ coefficient of the quotient of these two ratios is $p[x^d](U/V)$ and belongs to $p\mathbf Z_p$, contradicting the choice of $d$.

## Three powers at every digit

Telescoping gives
$$
 U(x)^{tp^r}= U(x^{p^r})^t\prod_{j=0}^{r-1}\exp\big(t p^{r-j}G(x^{p^j})\big).
$$
The second term in the claimed difference has the same product starting at $j=1$. Thus every surviving monomial uses at least one factor from level zero. The tail $U(x^{p^r})^t$ is integral and its degrees are multiples of $p^r$. We only need terms in the remaining exponential factors whose total degree is a multiple of $p^r$. Each coefficient involves finitely many terms.

Choose multiplicity $m\ge1$ for a pair $(j,h)$. These $m$ copies have degree $D=p^j h$ each and coefficient $(t p^{r-j}g_h)^m/m!$. Reserve one factor of $t$ from a level-zero copy. We will account for at least three further units of valuation at every threshold $l=1,\ldots,r$.

At threshold $l$, include just the copies with $j<l$, and put $q=p^l$. This multiset is nonempty because of level zero. The omitted degrees are zero modulo $q$, so its sum is also zero modulo $q$. For an included copy set $d=D\bmod q$. Its available contribution is:
 
* one unit from $p^{r-j}$ at every such threshold;
* two extra units if $d=0$. Writing $h=p^u b$, this can occur at most $u$ times;
* one extra unit if $2d\ge q$. Here $l>j+u$, and this is exactly a carry in doubling $b$ at boundary $l-j-u$. Each boundary is distinct. Legendre's formula counts these carries in $v\binom{2b}{b}$.

If the total contribution were below three, there could be no zero residue. A single residue cannot sum to zero modulo $q$. Two residues would both have to be below $q/2$, making their sum strictly between zero and $q$. Three or more copies already contribute three. The file Carry.lean checks this finite counting lemma for arbitrary moduli.

Account for each denominator $m!$ at threshold $j+1$. If every included group has multiplicity at most two, there is no cost at that threshold. If any included group has multiplicity at least three, its baseline alone leaves at least three even after its own factorial cost: $m-v_p(m!)\ge3$ for $m\ge3$ and $p\ge5$. For $m=3,4$ the factorial is a unit, and for $m\ge5$ use $v_p(m!)\le (m-1)/(p-1)$. Every other group has nonnegative baseline after its own cost. Thus three units survive at each threshold, giving $3r$ altogether. The reserved factor of $t$ gives the claimed normalized congruence.
