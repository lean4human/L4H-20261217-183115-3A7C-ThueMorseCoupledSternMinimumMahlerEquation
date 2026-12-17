# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum homogeneous Mahler order of Ding’s Thue–Morse-coupled Stern series

## Original statement

    For $k\ge 0$, call
    
    $$\sum_{i=0}^{k}p_i(x)F\!\left(x^{2^i}\right)=0,\qquad p_i\in\mathbb Q[x],\quad p_k\ne 0,$$
    
    an order-$k$ homogeneous scalar $2$-Mahler equation for $F$ in $\mathbb Q[[x]]$. Prove that the least possible order for the fixed series $F$ below is four. The signed minors below give a candidate for the attaining equation. Prove that its leading coefficient is nonzero and that the displayed coefficients satisfy the equation.

## Source or original work

    Yubo Ding, Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences, arXiv 2612.17056, version 2, 2026. Section 13, Question 5, the minimum-equation clause for the Thue–Morse-coupled Stern series.

## Definitions and assumptions

    Let $s=s_{\mathrm{TM}}\colon\mathbb N\to\mathbb N$ be the sequence with $s(0)=0$ and $s(1)=1$ and with the following recursion for every $n\ge 1$.
    
    $$s(2n)=s(n),\qquad s(2n+1)=s(n)+2s\!\left(n+(s(n)\bmod 2)\right)+1.$$
    
    Take $F(x)=\sum_{n\ge 0}s(n)x^n$ as a formal power series with rational coefficients. The same orders are obtained over $\mathbb Q(x)$ in $\mathbb Q((x))$ by clearing a common polynomial denominator.
    
    To specify the candidate operator, use the state $\bigl(s(n),s(2n+1),s(4n+1),s(4n+3),s(8n+5)\bigr)^{\mathsf T}$ and the digit matrices of Proposition 13.
    
    $$
    A_0=\begin{pmatrix}
    1&0&0&0&0\\
    0&0&1&0&0\\
    0&-2&3&0&0\\
    -3/2&-3/2&9/2&-1&1/2\\
    -3&0&6&-4&2
    \end{pmatrix},\qquad
    A_1=\begin{pmatrix}
    0&1&0&0&0\\
    0&0&0&1&0\\
    0&0&0&0&1\\
    0&0&-1&1&1\\
    -3&0&1&3&0
    \end{pmatrix}.
    $$
    
    Put $T(y)=A_0+yA_1$, $e=(1,0,0,0,0)$, and $r(y)=(4-3y,-3y,5y,-4y,y)$. In the following product, multiply the factors from left to right in increasing order of $j$.
    
    $$
    O_i(x)=e\prod_{j=i}^{3}T\!\left(x^{2^j}\right)\quad(0\le i<4),\qquad O_4(x)=e.
    $$
    
    Let $B(x)$ be the matrix with ordered rows $O_0(x),\ldots,O_4(x),r(x^{16})$. Write $B_{\widehat{i}}$ for the square matrix obtained by deleting row $i$, with indices starting at zero. The coefficient of $F(x^{2^i})$ in the candidate equation is
    
    $$p_i(x)=(-1)^i\det B_{\widehat{i}}(x)\quad(0\le i\le 4).$$
