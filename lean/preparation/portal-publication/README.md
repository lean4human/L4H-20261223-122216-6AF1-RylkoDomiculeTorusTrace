# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A row transfer identity for domicule tilings on a torus

## Original statement

    On a labelled $2n\times 2n$ square grid, identify opposite edges. From each cell take one undirected edge to each of its right, lower left, lower and lower right neighbours, with coordinates read modulo $2n$. Retain each edge separately, even if its endpoints duplicate those of another edge. A domicule tiling selects edges so that every cell belongs to exactly one selected edge. Diagonals may cross. Write $a(n)$ for the number of tilings, with $a(0)=1$ for the empty board.
    
    For $w=2n$, index a matrix $M_w$ by subsets of the columns. For entry $(F,T)$, cells of $F$ are already covered from the preceding row and cannot be used again. Choose horizontal edges in the current row or edges to the next row, using the same four directions and periodic columns. Each remaining cell of the current row must be covered once, and the next row must be hit once at each column of $T$ and nowhere else. Count the possible edge sets, including multiplicities of available edges.
    
    For every $n\ge 0$, $a(n)=\operatorname{tr}(M_{2n}^{2n})$. At size zero the only state is the empty subset and the zeroth power is the identity.

## Source or original work

    Dawid Ryłko states the trace identity and gives a row transfer program. His notes report computational checks of the periodic formula.

## Definitions and assumptions

    The size parameter is a nonnegative integer. Count each set of edges once. Rotations and reflections do not identify tilings. On the board of side two the horizontal and vertical neighbours each have two connecting edges and the diagonal neighbour has four.
