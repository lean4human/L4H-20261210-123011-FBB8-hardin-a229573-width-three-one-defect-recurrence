# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s OEIS A229573 empirical recurrence for width-three one-defect colourings

## Original statement

    Let $a(n)$ count the colourings of an $n\times 3$ array by the four available colours $0,1,2,3$ with exactly one monochromatic bond, with colours introduced in row-major order. A bond joins two horizontally, vertically, diagonally or antidiagonally adjacent cells. Equivalently, if a cell has colour $b$, each colour less than $b$ must already have appeared in an earlier cell in row-major order. Count each admissible colouring once, keeping the positions of cells fixed.
    
    Prove that, for every natural number $n>5$,
    $$
    a(n)=6a(n-1)-13a(n-2)+12a(n-3)-4a(n-4).
    $$

## Source or original work

    R. H. Hardin, OEIS A229573, entry dated 26 September 2013 (bibkey hardin2013a229573). NAME, OFFSET, and the first empirical FORMULA line. The recurrence line itself is unsigned and undated.

## Definitions and assumptions

    The array has free boundaries in both directions and every bond is counted once. The four colours are available, with no independent requirement that every colour occur. The OEIS sequence starts at $n=1$. The recurrence uses integer arithmetic; its smallest asserted index is $n=6$.
