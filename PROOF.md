# Non-diagonalizability of Razafimahatratra's Cayley digraphs on PSL₂(q) × PSL₂(q)

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/razafimahatratra-2612-10138-c64ac47de>
- **Source problem:** arXiv:2612.10138
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25031502>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

We prove Conjecture~4.1 and answer Question~4.2 of Razafimahatratra (`arXiv:2612.10138`): for every odd prime power $q \equiv 3 \pmod 4$, the arc-transitive Cayley digraph $\Gamma_q = \Cay(\PSL_2(q) \times \PSL_2(q), C_q)$ (vertex-primitive for $q > 3$) is non-diagonalizable over $\C$, with $0$ an eigenvalue of $\Gamma_q$ and of $B_q = (\Phi \otimes \Phi)(C_q)$, $\rank(B_q) - \rank(B_q^2) \ge q$, and an explicit vector $f \in \C^{G_q \times G_q}$ satisfying $A_{\Gamma_q} f \neq 0$, $A_{\Gamma_q}^2 f = 0$. Lifting $B_q$ to a two-dimensional $\PSL_2(q)$-invariant zero-marginal subspace of $\C^{\PG_1(q)^3}$, $A_3$-symmetry collapses the three branches of $C_q$, coordinate-swap symmetry relates the operator to its adjoint, and an odd-cubic quadratic character sum yields a nilpotent $2 \times 2$ block. The full graph-level statement of Conjecture~4.1 is independently computer-checked in Lean using only standard axioms, while the three-point lift and rank-drop bound for Question~4.2 are proved in prose here.

## Introduction and main result

Unlike undirected graphs, finite digraphs need not have diagonalizable adjacency matrices. Asking how much symmetry forces diagonalizability goes back to Cameron~\cite{Cameron1983}, Godsil~\cite{Godsil1982} (vertex-transitive covers), and Babai~\cite{Babai1985}, who constructed non-diagonalizable arc-transitive digraphs and asked (\cite[Problem~1.4]{Babai1985}) for $2$-arc-transitive or vertex-primitive ones. Li, Xia, Zhou, and Zhu~\cite{LiXiaZhouZhu2024} answered both affirmatively and conjectured (\cite{LiXiaZhouZhu2024}; see \cite[Conjecture~1.1]{Razafimahatratra2026}) that every vertex-primitive arc-transitive digraph is diagonalizable (see also~\cite{Razafimahatratra2024}).

Razafimahatratra~\cite{Razafimahatratra2026} disproved this via the Cayley digraphs $\Gamma_q = \Cay(G_q \times G_q, C_q)$ on $G_q = \PSL_2(q)$ defined in Theorem~(thm:main), showing (\cite[Section~2]{Razafimahatratra2026}) that $\Gamma_q$ is arc-transitive for all odd prime powers $q$, vertex-primitive for $q > 3$, and non-symmetric iff $q \equiv 3 \pmod 4$. Using the permutation representation $\Phi$ of $G_q$ on $\PG_1(q)$ and $B_q = (\Phi \otimes \Phi)(C_q)$, he verified $\rank(B_q) - \rank(B_q^2) \ge q$ computationally for $7 \le q \le 100$ with $q \equiv 3 \pmod 4$ (getting product families in \cite[Theorem~1.2 and Corollary~1.3]{Razafimahatratra2026}) and posed \cite[Conjecture~4.1 and Question~4.2]{Razafimahatratra2026} for a genuine non-product infinite family. We settle both in full generality.

**Theorem.** 
Let $q = p^k$ be an odd prime power with $q \equiv 3 \pmod 4$, let $G_q = \PSL_2(q) = \SL_2(q)/\{\pm I\}$, and let $h = \pm \bigl[\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr] \in G_q$. Let $\cU = \{g h g^{-1} : g \in G_q\}$ be the conjugacy class of $h$ in $G_q$, let $O_q = \{(x, x^{-1}) : x \in \cU\} \subseteq G_q \times G_q$, and let $\psi \in \Sym(G_q \times G_q)$ be defined by $(g_1, g_2)^\psi = (g_2^{-1}, g_2^{-1} g_1)$. Set
\[
C_q = O_q \cup O_q^\psi \cup O_q^{\psi^2} = \bigl\{(x, x^{-1}),\, (x, x^2),\, (x^{-2}, x^{-1}) : x \in \cU\bigr\},
\]
and let $\Gamma_q = \Cay(G_q \times G_q, C_q)$ be the Cayley digraph on $G_q \times G_q$ with arcs $(g_1, g_2) \to (h_1, h_2)$ whenever $(h_1 g_1^{-1}, h_2 g_2^{-1}) \in C_q$.

Then the adjacency matrix $A_{\Gamma_q}$ is not diagonalizable over $\C$. Moreover, $0$ is an eigenvalue of $\Gamma_q$ and of the reduced permutation-module matrix $B_q = (\Phi \otimes \Phi)(C_q)$ on $\C^{\PG_1(q) \times \PG_1(q)}$, with
\[
\rank(B_q) - \rank(B_q^2) \ge q
\]
(so $B_q$ has at least $q$ Jordan blocks of size at least $2$ for the eigenvalue $0$), and there is an explicit vector $f \in \C^{G_q \times G_q}$ satisfying $A_{\Gamma_q} f \neq 0$ and $A_{\Gamma_q}^2 f = 0$.

Combined with \cite[Corollaries~2.4 and~2.7]{Razafimahatratra2026}, Theorem~(thm:main) shows that $\{\Gamma_q : q > 3 \text{ odd prime power},\, q \equiv 3 \pmod 4\}$ is a genuine non-product infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs. (At $q = 3$, $\Gamma_3$ is non-diagonalizable and arc-transitive, though not vertex-primitive because $\PSL_2(3) \cong A_4$ is not simple.)

Our proof is elementary and avoids character theory: Section~2 parametrizes the unipotent class $\cU$ and reduces $A_{\Gamma_q}$ to an operator $T \sim B_q$ on $\C^{\PG_1(q)^2}$, Section~3 lifts $T$ to a two-dimensional $G_q$-invariant zero-marginal subspace of $\C^{\PG_1(q)^3}$ on which $T$ acts as a rank-$1$ nilpotent block, and Section~4 slices the third coordinate to prove Theorem~(thm:main).

Throughout, let $\F_q$ be the finite field of odd prime-power order $q = p^k \equiv 3 \pmod 4$. Write $S = \{r^2 : r \in \F_q^\times\}$ for the nonzero squares, $N = \F_q^\times \setminus S$ for the non-squares, and $\eta : \F_q \to \{-1, 0, 1\}$ for the quadratic character ($\eta(0) = 0$, $\eta|_S = 1$, $\eta|_N = -1$). Because $q \equiv 3 \pmod 4$, we have $|S| = |N| = (q - 1)/2$, $\eta(-1) = -1$, and $-S = N$. Set $\varepsilon = \eta(2) \in \{-1, 1\}$. We match the arc convention $(h_1 g_1^{-1}, h_2 g_2^{-1}) \in C_q$ of~\cite{Razafimahatratra2026}, so that $(A_{\Gamma_q} f)(g_1, g_2) = \sum_{(u, v) \in C_q} f(u g_1, v g_2)$ for $f \in \C^{G_q \times G_q}$.

## Unipotent parametrization and the reduced operator

For $z \in \F_q^\times$ and $t \in \F_q$, define the trace-$2$ matrices in $\SL_2(q)$
\[
H(z) = \begin{bmatrix} 1 & z \\ 0 & 1 \end{bmatrix}, \qquad
W(t, z) = \begin{bmatrix} 1 + t z & t^2 z \\ -z & 1 - t z \end{bmatrix},
\]
and write $h_z = \pm H(z) \in G_q$ and $w(t, z) = \pm W(t, z) \in G_q$. Directly, $\det W(t, z) = 1$, $\tr H(z) = \tr W(t, z) = 2$, $H(z)^{-1} = H(-z)$, and $W(t, z)^{-1} = W(t, -z)$.

**Lemma.** 
\leavevmode

- The $q^2 - 1$ elements $\{h_z : z \in \F_q^\times\} \cup \{w(t, z) : t \in \F_q,\, z \in \F_q^\times\}$ in $G_q$ are pairwise distinct and partition into disjoint sets $\cU \sqcup \cU^{-1}$ as
\begin{align*}
\cU &= \{h_s : s \in S\} \sqcup \{w(t, s) : t \in \F_q,\, s \in S\}, \\
\cU^{-1} &= \{h_z : z \in N\} \sqcup \{w(t, z) : t \in \F_q,\, z \in N\},
\end{align*}
with $|\cU| = |\cU^{-1}| = (q^2 - 1)/2$.

- Set $\cB = \{(1, -1)\}$ if $p = 3$ and $\cB = \{(1, -1),\, (1, 2),\, (-2, -1)\}$ if $p > 3$, and put $m = |\cB| \in \{1, 3\}$. Writing $O_{(\alpha, \beta)} = \{(x^\alpha, x^\beta) : x \in \cU\}$, we have $(1, 1) \notin C_q$, the disjoint union $C_q = \bigsqcup_{(\alpha, \beta) \in \cB} O_{(\alpha, \beta)}$ of size $m(q^2 - 1)/2$, and $\tau(C_q) = C_q^{-1}$ for the coordinate swap $\tau(g_1, g_2) = (g_2, g_1)$.

**Proof.** 
Since $q$ is odd, every $M \in \{H(z), W(t, z)\}$ satisfies $\tr(M) = 2 \neq -2 = \tr(-M)$, so $M_1 = \pm M_2$ in $\SL_2(q)$ if and only if $M_1 = M_2$. From $M_{2, 1} = 0$ one recovers $M = H(z)$ with $z = M_{1, 2}$, while from $M_{2, 1} \neq 0$ one recovers $M = W(t, z)$ with $z = -M_{2, 1}$ and $t = (M_{1, 1} - 1)/z$; hence all $(q - 1) + q(q - 1) = q^2 - 1$ elements are distinct in $G_q$. For any $g = \bigl[\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr] \in \SL_2(q)$,
\[
g H(1) g^{-1} = \begin{bmatrix} 1 - a c & a^2 \\ -c^2 & 1 + a c \end{bmatrix},
\]
which equals $H(a^2)$ ($a^2 \in S$) if $c = 0$ and $W(-a/c, c^2)$ ($c^2 \in S$) if $c \neq 0$. Conversely, for any $s = r^2 \in S$ ($r \in \F_q^\times$) and $t \in \F_q$, conjugating $H(1)$ by $\bigl[\begin{smallmatrix} r & 0 \\ 0 & r^{-1} \end{smallmatrix}\bigr] \in \SL_2(q)$ yields $H(s)$ and conjugating by $\bigl[\begin{smallmatrix} -tr & -r^{-1} \\ r & 0 \end{smallmatrix}\bigr] \in \SL_2(q)$ yields $W(t, s)$. Thus $\cU$ consists precisely of the elements with $z \in S$, of cardinality $(q + 1)|S| = (q^2 - 1)/2$. Since $h_z^{-1} = h_{-z}$, $w(t, z)^{-1} = w(t, -z)$, and $-S = N$, inversion maps $\cU$ bijectively onto the disjoint subset with $z \in N$, proving~(1).

For~(2), direct application of $\psi$ gives $O_q = O_{(1, -1)}$, $O_q^\psi = O_{(1, 2)}$, and $O_q^{\psi^2} = O_{(-2, -1)}$. Every $x \in \cU$ is conjugate to $h_1$ and therefore has prime order $p$, so $(1, 1) \notin C_q$. When $p = 3$ we have $x^2 = x^{-1}$ and $x^{-2} = x$, collapsing all three sets to $O_{(1, -1)}$; when $p > 3$ any overlap between two of the three sets forces $u^3 = 1$ or $v^3 = 1$ for an element of order $p$, which is impossible (see also \cite[Proposition~2.1]{Razafimahatratra2026}). Finally, $\tau(x, x^{-1}) = (x, x^{-1})^{-1} \in O_{(1, -1)}^{-1}$, $\tau(x, x^2) = (x^{-2}, x^{-1})^{-1} \in O_{(-2, -1)}^{-1}$, and $\tau(x^{-2}, x^{-1}) = (x, x^2)^{-1} \in O_{(1, 2)}^{-1}$, giving $\tau(C_q) = C_q^{-1}$.

Realize the projective line homogeneously as $\PG_1(q) = (\F_q^2 \setminus \{0\})/\F_q^\times$, writing $[v] = [v_1 : v_2]$ for the line through $v = (v_1, v_2)^T \neq 0$, with the left $G_q$-action $(\pm M) \cdot [v] = [M v]$ for $M \in \SL_2(q)$. Set $e_1 = (1, 0)^T$ and $e_2 = (0, 1)^T$, and distinguish the four points
\begin{align*}
\infty &= [e_1] = [1 : 0], & 0 &= [e_2] = [0 : 1], \\
1 &= [e_1 + e_2] = [1 : 1], & -1 &= [-e_1 + e_2] = [-1 : 1].
\end{align*}
Recall that $G_q$ acts $2$-transitively on $\PG_1(q)$, and every point other than $\infty$ has a unique representative $[x : 1]$ with $x \in \F_q$.

Endow $W = \C^{\PG_1(q) \times \PG_1(q)}$ with the standard Hermitian inner product
\[
\langle \phi_1, \phi_2 \rangle_W = \sum_{P, Q \in \PG_1(q)} \phi_1(P, Q)\overline{\phi_2(P, Q)},
\]
and define the pullback $\pi^* : W \to \C^{G_q \times G_q}$ by $(\pi^* \phi)(g_1, g_2) = \phi(g_1 \cdot \infty, g_2 \cdot \infty)$ together with the operators $T_{(\alpha, \beta)}, T \in \End(W)$ given by
\[
(T_{(\alpha, \beta)} \phi)(P, Q) = \sum_{x \in \cU} \phi(x^\alpha \cdot P,\, x^\beta \cdot Q), \qquad
T = \sum_{(\alpha, \beta) \in \cB} T_{(\alpha, \beta)}.
\]
Transitivity of $G_q$ on $\PG_1(q)$ makes $(g_1, g_2) \mapsto (g_1 \cdot \infty, g_2 \cdot \infty)$ surjective and hence $\pi^*$ injective. By Lemma~(lem:unipotent)(2), $(T\phi)(P, Q) = \sum_{(u, v) \in C_q} \phi(u \cdot P, v \cdot Q)$, so for every $\phi \in W$ and $(g_1, g_2) \in G_q \times G_q$,
\[
(A_{\Gamma_q}(\pi^* \phi))(g_1, g_2) = \sum_{(u, v) \in C_q} \phi\bigl(u \cdot (g_1 \cdot \infty),\, v \cdot (g_2 \cdot \infty)\bigr) = (\pi^*(T \phi))(g_1, g_2),
\]
that is, $A_{\Gamma_q} \circ \pi^* = \pi^* \circ T$. Letting $(\tau \phi)(P, Q) = \phi(Q, P)$ on $W$, reindexing by $(P', Q') = (u \cdot P, v \cdot Q)$ and invoking $\tau(C_q) = C_q^{-1}$ yields
\[
(T^* \phi)(P, Q) = \sum_{(u, v) \in C_q} \phi(u^{-1} \cdot P,\, v^{-1} \cdot Q) = \sum_{(u, v) \in C_q} \phi(v \cdot P,\, u \cdot Q) = (\tau T \tau \phi)(P, Q),
\]
so $T^* = \tau T \tau$. In the standard point basis of $W$, $T$ is a real matrix with transpose $T^T = T^* = \tau T \tau$. Under either left or right permutation-matrix convention for $\Phi : G_q \to \GL_{\PG_1(q)}(\C)$, the matrix $B_q = (\Phi \otimes \Phi)(C_q)$ equals either $T$ or $T^T = \tau T \tau$, and is therefore similar to $T$ (since $\tau^2 = \id_W$).

## The two-dimensional invariant space \texorpdfstring{$\cZ$
{Z} and its nilpotent block}

Pass to $\C^{\PG_1(q)^3}$ with the standard Hermitian inner product
\[
\langle \Phi_1, \Phi_2 \rangle = \sum_{P, Q, R \in \PG_1(q)} \Phi_1(P, Q, R)\overline{\Phi_2(P, Q, R)}.
\]
Extend $T_{(\alpha, \beta)}$ and $T$ to $\C^{\PG_1(q)^3}$ by acting on the first two coordinates $(P, Q)$ while holding $R$ fixed, and abbreviate $L = T_{(1, -1)}$:
\[
(L \Phi)(P, Q, R) = \sum_{x \in \cU} \Phi(x \cdot P,\, x^{-1} \cdot Q,\, R).
\]
As in Section~2, the adjoint $L^*$ satisfies $(L^* \Phi)(P, Q, R) = \sum_{x \in \cU} \Phi(x^{-1} \cdot P, x \cdot Q, R) = (\tau_{12} L \tau_{12} \Phi)(P, Q, R)$, where $(\tau_{12} \Phi)(P, Q, R) = \Phi(Q, P, R)$.

Let $\cZ \subseteq \C^{\PG_1(q)^3}$ be the subspace of functions $\Psi$ that are diagonally $G_q$-invariant, meaning $\Psi(g \cdot P, g \cdot Q, g \cdot R) = \Psi(P, Q, R)$ for all $g \in G_q$, and have all three marginals equal to zero: for all $P, Q, R \in \PG_1(q)$,
\[
\sum_{P' \in \PG_1(q)} \Psi(P', Q, R) = \sum_{Q' \in \PG_1(q)} \Psi(P, Q', R) = \sum_{R' \in \PG_1(q)} \Psi(P, Q, R') = 0.
\]
Define two explicit real-valued functions $\sigma, \kappa : \PG_1(q)^3 \to \R$ by
\[
\sigma(P, Q, R) = \frac{1}{q + 1}\Bigl((q + 1)^2 \delta_{P = Q = R} - (q + 1)(\delta_{P = Q} + \delta_{Q = R} + \delta_{R = P}) + 2\Bigr)
\]
and, with $\det(u, v) = u_1 v_2 - u_2 v_1$ for $u, v, w \in \F_q^2 \setminus \{0\}$,
\[
\kappa([u], [v], [w]) = \eta\bigl(\det(u, v)\det(v, w)\det(w, u)\bigr).
\]

The key structural observation is that $\cZ$ is two-dimensional and $A_3$-invariant, so all three $\psi$-branches of $C_q$ act identically on $\cZ$.

**Lemma.** 
\leavevmode

- Both $\sigma$ and $\kappa$ are well-defined elements of $\cZ$; $\sigma$ is totally $S_3$-symmetric and $\kappa$ is totally $S_3$-antisymmetric in $(P, Q, R)$, $\langle \sigma, \kappa \rangle = 0$, and $\|\sigma\|^2 = \|\kappa\|^2 = (q + 1)q(q - 1)$.

- We have $\cZ = \spn_{\C}(\sigma, \kappa)$.

- Both $L$ and $L^*$ preserve $\cZ$, and $T_{(\alpha, \beta)}|_{\cZ} = L|_{\cZ}$ for every $(\alpha, \beta) \in \cB$, whence $T|_{\cZ} = m L|_{\cZ}$.

**Proof.** 
For~(1), rescaling $u \mapsto \lambda u$ ($\lambda \in \F_q^\times$) multiplies $\det(u, v)\det(w, u)$ by $\lambda^2 \in S$ and thus preserves $\eta$ (and similarly for $v$ and $w$), so $\kappa$ is well defined on $\PG_1(q)^3$. Because $\det(M u, M v) = (\det M)\det(u, v) = \det(u, v)$ for $M \in \SL_2(q)$, $\kappa$ is $G_q$-invariant; $\sigma$ is manifestly $G_q$-invariant and $S_3$-symmetric. Swapping two arguments of $\kappa$ negates $\det(u, v)\det(v, w)\det(w, u)$, and since $\eta(-1) = -1$, $\kappa$ is totally $S_3$-antisymmetric (in particular, $\kappa = 0$ on triples with a repeated point and $\kappa \in \{\pm 1\}$ on distinct triples).

By $S_3$-symmetry and antisymmetry, it suffices to verify the middle marginal $\sum_Q \Phi(P, Q, R) = 0$. For $\sigma$, summing $(q + 1)\sigma(P, Q, R)$ over $Q$ gives $(q + 1)^2 - (q + 1)(q + 3) + 2(q + 1) = 0$ when $P = R$, and $-(q + 1)(2) + 2(q + 1) = 0$ when $P \neq R$. For $\kappa$, the sum vanishes trivially if $P = R$. If $P \neq R$, $2$-transitivity of $G_q$ on $\PG_1(q)$ moves $(P, R) \mapsto (0, \infty)$, so by $G_q$-invariance $\sum_Q \kappa(P, Q, R) = \sum_Q \kappa(0, Q, \infty)$. The terms $Q \in \{\infty, 0\}$ vanish, while $Q = [y : 1]$ ($y \in \F_q^\times$) gives $\det(e_2, y e_1 + e_2)\det(y e_1 + e_2, e_1)\det(e_1, e_2) = (-y)(-1)(1) = y$, so the sum equals $\sum_{y \in \F_q^\times} \eta(y) = |S| - |N| = 0$.

Thus $\sigma, \kappa \in \cZ$. Because $\tau_{12}$ is unitary with $\tau_{12}\sigma = \sigma$ and $\tau_{12}\kappa = -\kappa$, we have $\langle \sigma, \kappa \rangle = 0$. Grouping $\PG_1(q)^3$ into $q + 1$ diagonal triples (where $\sigma = \frac{q(q - 1)}{q + 1}$), $3(q + 1)q$ two-equal triples (where $\sigma = -\frac{q - 1}{q + 1}$), and $(q + 1)q(q - 1)$ distinct triples (where $\sigma = \frac{2}{q + 1}$ and $\kappa = \pm 1$) yields $\|\kappa\|^2 = (q + 1)q(q - 1)$ and
\[
\|\sigma\|^2 = \frac{(q + 1)q(q - 1)}{(q + 1)^2}\bigl(q(q - 1) + 3(q - 1) + 4\bigr) = (q + 1)q(q - 1) = \|\kappa\|^2.
\]

For~(2), consider the six triples
\begin{align*}
T_1 &= (\infty, \infty, \infty), & T_2 &= (\infty, 0, \infty), & T_3 &= (0, \infty, \infty), \\
T_4 &= (0, 0, \infty), & T_5 &= (0, 1, \infty), & T_6 &= (0, -1, \infty).
\end{align*}
Every triple $(P, Q, R) \in \PG_1(q)^3$ lies in the $G_q$-orbit of one of $T_1, \dots, T_6$. By $2$-transitivity of $G_q$ on $\PG_1(q)$, any triple with a repeated entry maps to $T_1$ (all equal), $T_2$ ($P = R \neq Q$), $T_3$ ($Q = R \neq P$), or $T_4$ ($P = Q \neq R$). If $P, Q, R$ are pairwise distinct, $2$-transitivity moves $(P, R) \mapsto (0, \infty)$, sending $Q$ to $[y : 1]$ with $y \in \F_q^\times$; writing $y = \delta r^2$ with $\delta \in \{1, -1\}$ and $r \in \F_q^\times$ (using $\F_q^\times = S \sqcup (-S)$), the diagonal element $D_{r^{-1}} = \pm \bigl[\begin{smallmatrix} r^{-1} & 0 \\ 0 & r \end{smallmatrix}\bigr] \in G_q$ fixes $0$ and $\infty$ while sending $[y : 1] \mapsto [r^{-1} y : r] = [\delta : 1]$, yielding $T_5$ ($\delta = 1$) or $T_6$ ($\delta = -1$).

Any $\Psi \in \cZ$ is therefore determined by $\psi_i = \Psi(T_i)$ ($1 \le i \le 6$). By $2$-transitivity, all $q$ off-diagonal terms in each marginal through $(\infty, \infty, \infty)$ lie in the orbit of $T_2$, $T_3$, or $T_4$ respectively, so the three zero-marginal equations read
\[
\psi_1 + q\psi_2 = \psi_1 + q\psi_3 = \psi_1 + q\psi_4 = 0.
\]
Similarly, the middle marginal at $(0, Q, \infty)$ splits into $Q = \infty$ ($T_3$), $Q = 0$ ($T_4$), $Q = [y : 1]$ with $y \in S$ ($T_5$, via $D_{r^{-1}}$), and $y \in N$ ($T_6$), giving $\psi_3 + \psi_4 + \frac{q - 1}{2}(\psi_5 + \psi_6) = 0$. Hence $\psi_2 = \psi_3 = \psi_4 = -\psi_1/q$ and $\psi_5 + \psi_6 = 4\psi_1/(q(q - 1))$, leaving at most two free parameters ($\psi_1$ and $\psi_5 - \psi_6$). Since $\sigma, \kappa \in \cZ$ are orthogonal and nonzero, $\cZ = \spn_{\C}(\sigma, \kappa)$.

For~(3), conjugating the summation variable $x \mapsto g^{-1} x g$ inside $\cU$ shows that $L$ and $L^*$ preserve diagonal $G_q$-invariance, and because $x \cdot$ and $x^{-1} \cdot$ are bijections on $\PG_1(q)$, all three marginals of $L\Phi$ and $L^*\Phi$ vanish term-by-term for $\Phi \in \cZ$. Thus $L(\cZ), L^*(\cZ) \subseteq \cZ$. By~(1)–(2), every $\Psi \in \cZ$ is invariant under cyclic ($A_3$) permutations $(P, Q, R) \mapsto (Q, R, P) \mapsto (R, P, Q)$. Applying diagonal $G_q$-invariance of $\Phi \in \cZ$ (multiplying all three arguments by $x^{-1}$ or $x$) followed by $A_3$-invariance of both $\Phi$ and $L\Phi \in \cZ$ yields
\[
(T_{(1, 2)}\Phi)(P, Q, R) = \sum_{x \in \cU} \Phi(P, x \cdot Q, x^{-1} \cdot R) = (L\Phi)(Q, R, P) = (L\Phi)(P, Q, R)
\]
and
\[
(T_{(-2, -1)}\Phi)(P, Q, R) = \sum_{x \in \cU} \Phi(x^{-1} \cdot P, Q, x \cdot R) = (L\Phi)(R, P, Q) = (L\Phi)(P, Q, R).
\]
Hence $T_{(\alpha, \beta)}|_{\cZ} = L|_{\cZ}$ for all $(\alpha, \beta) \in \cB$, so $T|_{\cZ} = m L|_{\cZ}$.

We now compute the exact $2 \times 2$ matrix of $L|_{\cZ}$ in the basis $\{\sigma, \kappa\}$. The crucial cancellation of the trace occurs when $(L + L^*)\kappa$ is evaluated at $(\infty, 0, 1)$, where the determinant product becomes an odd cubic polynomial in an affine coordinate.

**Lemma.** 
On $\cZ = \spn_{\C}(\sigma, \kappa)$, we have
\[
L \sigma = \frac{q + 1}{2}(\sigma - \varepsilon \kappa), \qquad
L \kappa = \frac{q + 1}{2}(\varepsilon \sigma - \kappa).
\]

**Proof.** 
By Lemma~(lem:Z-basis)(2)–(3), write $L\sigma = a\sigma + c\kappa$ and $L\kappa = b\sigma + d\kappa$ for scalars $a, b, c, d \in \C$.

We first find $a$ and $b$ by evaluating at $T_1 = (\infty, \infty, \infty)$, splitting $x \in \cU$ via Lemma~(lem:unipotent)(1). For the $(q - 1)/2$ elements $x = h_s$ ($s \in S$), we have $H(s)e_1 = H(-s)e_1 = e_1$, giving the triple $T_1$, where $\sigma(T_1) = \frac{q(q - 1)}{q + 1}$ and $\kappa(T_1) = 0$. For the $q(q - 1)/2$ elements $x = w(t, s)$ ($t \in \F_q$, $s \in S$), the vectors $u = W(t, s)e_1 = (1 + ts, -s)^T$ and $v = W(t, -s)e_1 = (1 - ts, s)^T$ satisfy
\[
\det(u, v)\det(v, e_1)\det(e_1, u) = (2s)(-s)(-s) = 2s^3 \neq 0.
\]
Hence $[u], [v], [e_1]$ are pairwise distinct, so on this triple $\sigma$ equals $2/(q + 1)$ and $\kappa$ equals $\eta(2s^3) = \eta(2) = \varepsilon$ (since $s^3 \in S$). Summing over $\cU$ yields
\[
(L\sigma)(T_1) = \frac{q - 1}{2}\cdot \frac{q(q - 1)}{q + 1} + \frac{q(q - 1)}{2}\cdot \frac{2}{q + 1} = \frac{q + 1}{2}\,\sigma(T_1)
\]
and $(L\kappa)(T_1) = \frac{q(q - 1)}{2}\,\varepsilon = \varepsilon \frac{q + 1}{2}\,\sigma(T_1)$. Because $\kappa(T_1) = 0$ and $\sigma(T_1) \neq 0$, evaluating at $T_1$ yields $a = \frac{q + 1}{2}$ and $b = \varepsilon \frac{q + 1}{2}$.

Next, adjoint-swap symmetry $L^* = \tau_{12} L \tau_{12}$ together with $\tau_{12}\sigma = \sigma$, $\tau_{12}\kappa = -\kappa$, and $\|\sigma\|^2 = \|\kappa\|^2$ (Lemma~(lem:Z-basis)(1)) gives
\[
c\|\kappa\|^2 = \langle L\sigma, \kappa \rangle = \langle \sigma, \tau_{12} L \tau_{12} \kappa \rangle = -\langle \tau_{12}\sigma, L\kappa \rangle = -\langle \sigma, L\kappa \rangle = -b\|\sigma\|^2,
\]
so $c = -b = -\varepsilon \frac{q + 1}{2}$. Moreover, $L^*\kappa = \tau_{12} L(\tau_{12}\kappa) = -\tau_{12}(b\sigma + d\kappa) = -b\sigma + d\kappa$, whence
\[
(L + L^*)\kappa = 2 d \kappa.
\]

Finally, we determine $d$ by evaluating $(L + L^*)\kappa$ at $(\infty, 0, 1) = ([e_1], [e_2], [e_1 + e_2])$. Since $\det(e_1, e_2)\det(e_2, e_1 + e_2)\det(e_1 + e_2, e_1) = (1)(-1)(-1) = 1$, we have $\kappa(\infty, 0, 1) = 1$, so $((L + L^*)\kappa)(\infty, 0, 1) = 2d$. On the other hand, substituting $y = x^{-1} \in \cU^{-1}$ in $L^*\kappa$ and applying Lemma~(lem:unipotent)(1) gives
\[
((L + L^*)\kappa)(\infty, 0, 1) = \sum_{y \in \cU \sqcup \cU^{-1}} \kappa(y \cdot \infty,\, y^{-1} \cdot 0,\, 1).
\]
For $y = h_z$ ($z \in \F_q^\times$), the vectors $u = H(z)e_1 = (1, 0)^T$ and $v = H(-z)e_2 = (-z, 1)^T$ satisfy $\det(u, v)\det(v, e_1 + e_2)\det(e_1 + e_2, u) = (1)(-(1 + z))(-1) = 1 + z$, contributing
\[
\sum_{z \in \F_q^\times} \eta(1 + z) = \sum_{z \in \F_q} \eta(1 + z) - \eta(1) = -1.
\]
For $y = w(t, z)$ ($t \in \F_q$, $z \in \F_q^\times$), the vectors $u = W(t, z)e_1 = (1 + tz, -z)^T$ and $v = W(t, -z)e_2 = (-t^2 z, 1 + tz)^T$ have determinants $\det(u, v) = (1 + tz)^2 - t^2 z^2 = 1 + 2tz$, $\det(v, e_1 + e_2) = -(1 + t(t + 1)z)$, and $\det(e_1 + e_2, u) = -(1 + (t + 1)z)$, whose product is
\[
H_t(z) = (1 + 2tz)\bigl(1 + (t + 1)z\bigr)\bigl(1 + t(t + 1)z\bigr).
\]
Fix $t \in \F_q$. If $t = 0$, then $H_0(z) = 1 + z$; if $t = -1$, then $H_{-1}(z) = 1 - 2z$; in both cases $\sum_{z \in \F_q} \eta(H_t(z)) = 0$ because $q$ is odd. If $t \in \F_q \setminus \{0, -1\}$, the affine bijection $w = t(t + 1)z + \frac{t + 1}{2}$ on $\F_q$ rewrites the three factors of $H_t(z)$ as $\frac{2w}{t + 1}$, $\frac{1}{t}\bigl(w + \frac{t - 1}{2}\bigr)$, and $w - \frac{t - 1}{2}$, so that
\[
H_t(z) = \frac{2}{t(t + 1)}\, w\left(w^2 - \left(\frac{t - 1}{2}\right)^2\right).
\]
This right-hand side is an odd function of $w$, so pairing $w$ with $-w$ and using $\eta(-1) = -1$ gives $\sum_{z \in \F_q} \eta(H_t(z)) = 0$. Subtracting the $z = 0$ term ($H_t(0) = 1$) yields $\sum_{z \in \F_q^\times} \eta(H_t(z)) = -1$ for every $t \in \F_q$. Summing over $h_z$ and all $q$ values of $t$ gives $2d = -1 + q(-1) = -(q + 1)$, so $d = -\frac{q + 1}{2}$.

## Proof of Theorem~(thm:main
)

**Proof (Proof of Theorem~(thm:main)).** 
Combining Lemma~(lem:Z-basis)(3) ($T|_{\cZ} = m L|_{\cZ}$) with Lemma~(lem:L-matrix) and $\varepsilon^2 = 1$, we obtain on $\cZ$
\[
T \sigma = m \frac{q + 1}{2}(\sigma - \varepsilon \kappa), \qquad
T(\sigma - \varepsilon \kappa) = m \frac{q + 1}{2}\bigl((\sigma - \varepsilon \kappa) - \varepsilon(\varepsilon \sigma - \kappa)\bigr) = 0.
\]
For each $R \in \PG_1(q)$, slice the third coordinate at $R$ to define $\sigma_R, \kappa_R, w_R \in W$ by
\[
\sigma_R(P, Q) = \sigma(P, Q, R), \qquad
\kappa_R(P, Q) = \kappa(P, Q, R), \qquad
w_R = \sigma_R - \varepsilon \kappa_R.
\]
Because $T$ acts only on $(P, Q)$, every $R \in \PG_1(q)$ satisfies
\[
T \sigma_R = m \frac{q + 1}{2}\, w_R \qquad \text{and} \qquad T w_R = 0.
\]
Since $m \frac{q + 1}{2} \ge 2 > 0$, every $w_R = \frac{2}{m(q + 1)} T\sigma_R$ lies in $\ker(T) \cap \im(T)$.

We determine the Gram inner products $\langle w_R, w_{R'} \rangle_W$ in $W$. For any $g \in G_q$, diagonal $G_q$-invariance of $\sigma$ and $\kappa$ gives $w_{g \cdot R}(g \cdot P, g \cdot Q) = w_R(P, Q)$, and $(P, Q) \mapsto (g \cdot P, g \cdot Q)$ is unitary on $W$, so $\langle w_{g \cdot R}, w_{g \cdot R'} \rangle_W = \langle w_R, w_{R'} \rangle_W$. By transitivity of $G_q$ on $\PG_1(q)$, the squared norm $D = \|w_R\|_W^2$ is independent of $R$. Since $\tau \sigma_R = \sigma_R$ and $\tau \kappa_R = -\kappa_R$ are orthogonal in $W$, summing over $R \in \PG_1(q)$ and applying Lemma~(lem:Z-basis)(1) gives
\[
(q + 1) D = \sum_{R \in \PG_1(q)} \bigl(\|\sigma_R\|_W^2 + \|\kappa_R\|_W^2\bigr) = \|\sigma\|^2 + \|\kappa\|^2 = 2(q + 1)q(q - 1),
\]
so $D = 2q(q - 1) > 0$. By $2$-transitivity of $G_q$ on $\PG_1(q)$, $\langle w_R, w_{R'} \rangle_W$ takes a single constant value $C$ for all distinct pairs $R \neq R'$. From the third zero-marginal condition on $\sigma$ and $\kappa$ we have $\sum_{R' \in \PG_1(q)} w_{R'} = 0$; taking the inner product with $w_R$ yields $D + q C = 0$, whence $C = -2(q - 1) \neq 0$ and $D - C = 2(q^2 - 1) > 0$.

If $\sum_{R \in \PG_1(q) \setminus \{\infty\}} c_R w_R = 0$ for scalars $c_R \in \C$, taking the inner product with $w_\infty$ gives $C \sum_{R \neq \infty} c_R = 0$, so $\sum_{R \neq \infty} c_R = 0$; taking the inner product with each $w_{R_0}$ ($R_0 \neq \infty$) then gives $(D - C) c_{R_0} = 0$, forcing $c_{R_0} = 0$. Therefore $\{w_R : R \in \PG_1(q) \setminus \{\infty\}\}$ is a set of $q$ linearly independent vectors in $\ker(T) \cap \im(T)$. Applying rank--nullity to $T|_{\im(T)} : \im(T) \to \im(T^2)$ and using the similarity $B_q \sim T$ from Section~2 gives
\[
\rank(B_q) - \rank(B_q^2) = \rank(T) - \rank(T^2) = \dim\bigl(\ker(T) \cap \im(T)\bigr) \ge q.
\]

Finally, set $f = \pi^*(\sigma_\infty) \in \C^{G_q \times G_q}$. Since $\pi^*$ is injective, $A_{\Gamma_q} \circ \pi^* = \pi^* \circ T$, and $\|w_\infty\|_W^2 = 2q(q - 1) > 0$, we obtain
\[
A_{\Gamma_q} f = \pi^*(T \sigma_\infty) = m \frac{q + 1}{2}\, \pi^*(w_\infty) \neq 0,
\qquad
A_{\Gamma_q}^2 f = m \frac{q + 1}{2}\, \pi^*(T w_\infty) = 0.
\]
In particular, $0$ is an eigenvalue of $B_q$ and of $\Gamma_q$ (witnessed by $w_\infty$ and $A_{\Gamma_q} f$), and the Jordan chain $A_{\Gamma_q} f \neq 0$, $A_{\Gamma_q}^2 f = 0$ immediately precludes diagonalizability of $A_{\Gamma_q}$ over $\C$.

## Verification and Acknowledgments

The language model Gemini 4 Neon did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25031503>.

## References

- **[Babai1985]** L.~Babai, *Arc transitive covering digraphs and their eigenvalues*, J. Graph Theory **9** (1985), no.~3, 363--370, doi:10.1002/jgt.3190090308.

- **[Cameron1983]** P.~J. Cameron, *Automorphism groups of graphs*, in *Selected Topics in Graph Theory*, Vol.~2 (L.~W. Beineke and R.~J. Wilson, eds.), Academic Press, London, 1983, pp.~89--127.

- **[Godsil1982]** C.~D. Godsil, *Eigenvalues of graphs and digraphs*, Linear Algebra Appl. **46** (1982), 43--50, doi:10.1016/0024-3795(82)90024-6.

- **[LiXiaZhouZhu2024]** Y.~Li, B.~Xia, S.~Zhou, and W.~Zhu, *A solution to Babai's problems on digraphs with non-diagonalizable adjacency matrix*, Combinatorica **44** (2024), no.~1, 179--203, doi:10.1007/s00493-023-00068-x.

- **[Razafimahatratra2024]** A.~S. Razafimahatratra, *A note on non-diagonalizable vertex-primitive digraphs*, Australas. J. Combin. **89** (2024), no.~2, 305--322.

- **[Razafimahatratra2026]** A.~S. Razafimahatratra, *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*, arXiv:2612.10138, 2026.
