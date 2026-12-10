# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229635 recurrence for width-six colourings with two defects

## Original statement

    For each integer $n\ge 1$, let $a(n)$ count the $n\times 6$ arrays with entries in $\{0,1,2\}$ that satisfy the following rules. The bonds are the pairs below for which both cells lie in the array. There are exactly two bonds whose endpoints have the same colour.
    
    $$
    (i,j)\leftrightarrow(i,j+1),\qquad
    (i,j)\leftrightarrow(i+1,j+1),\qquad
    (i,j+1)\leftrightarrow(i+1,j).
    $$
    
    Scan the cells from left to right within each row, taking the rows from top to bottom. Whenever a colour appears, each smaller colour must already have appeared. Some colours may be unused.
    
    Hardin’s empirical formula asserts that for every natural number $n\ge31$, the following equality holds in $\mathbb{Z}$.
    
    $$a(n)=\sum_{j=1}^{27} c_j\,a(n-j).$$
    
    The coefficients, in increasing order of lag, are
    
    $$
    \begin{aligned}
    (c_1,\ldots,c_{27}) = (&54,-1140,11637,-54252,33192,658756,\\
     &-1921212,-1566516,12850374,-7108644,-35018232,\\
     &43506046,38500440,-85687812,-200796,75241308,\\
     &-31685592,-25769200,20878068,213348,-3655770,\\
     &608916,230904,-61761,-2790,1800,-125).
    \end{aligned}
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229635 (entry credited 27 September 2013). OEIS A229635, revision #7 (27 April 2021), the sole FORMULA (%F), beginning “Empirical: a(n) = 54*a(n-1)” and ending “for n > 30.” The count is defined in NAME (%N), with offset one in %O.

## Definitions and assumptions

    The sequence starts at $n=1$ and uses the count with free boundaries, six columns, three available colours, and exactly two monochromatic bonds. The recurrence is asserted for $n>30$.
