# A row transfer identity for domicule tilings on a torus

## Original statement

On a labelled $2n\times 2n$ square grid, identify opposite edges. From each cell take one undirected edge to each of its right, lower left, lower and lower right neighbours, with coordinates read modulo $2n$. Retain each edge separately, even if its endpoints duplicate those of another edge. A domicule tiling selects edges so that every cell belongs to exactly one selected edge. Diagonals may cross. Write $a(n)$ for the number of tilings, with $a(0)=1$ for the empty board.

For $w=2n$, index a matrix $M_w$ by subsets of the columns. For entry $(F,T)$, cells of $F$ are already covered from the preceding row and cannot be used again. Choose horizontal edges in the current row or edges to the next row, using the same four directions and periodic columns. Each remaining cell of the current row must be covered once, and the next row must be hit once at each column of $T$ and nowhere else. Count the possible edge sets, including multiplicities of available edges.

For every $n\ge 0$, $a(n)=\operatorname{tr}(M_{2n}^{2n})$. At size zero the only state is the empty subset and the zeroth power is the identity.

## Source or original work

Dawid Ryłko states the trace identity and gives a row transfer program. His notes report computational checks of the periodic formula.

## Definitions and assumptions

The size parameter is a nonnegative integer. Count each set of edges once. Rotations and reflections do not identify tilings. On the board of side two the horizontal and vertical neighbours each have two connecting edges and the diagonal neighbour has four.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Domicule tilings on even square tori and their asymptotic count

https://raw.githubusercontent.com/oeis/oeisdata/e5277e3ed4f00bb85f057accdfec21bb3509ec1c/seq/A401/A401670.seq

Paper 6b2b750c5291bc5a93a9394a / 5 / root

SHA-256: a82cf04755da14057822c6cc28471c05dc47ad9adfde505a8c101ce910f382b8

OEIS A401670, revision nine, lines five and six, the first formula on line nine and the row transition program on lines twelve through fifteen.

%N A401670 Number of domicule tilings of a 2n X 2n toroidal grid.
%C A401670 For n > 1, a(n) is the number of perfect matchings of the strong product C_2n X C_2n, which is the king's graph on the 2n X 2n torus. For n = 1 the torus has multiple edges, and each of them counts as a separate piece, as in A335586.
%C A401670 Terms a(0)-a(6) agree between two transfer-matrix programs, one by rows in exact integers and one by cells modulo primes. Only the modular program computed a(7) and a(8). It checks them with one more prime than the Chinese remainder theorem needs.
%H A401670 Dawid Ryłko, <a href="https://dawidrylko.github.io/lattice-dimers/notes/domicules/tori.html">Domicules: tilings of tori</a>.
%F A401670 a(n) = trace(M_{2n}^(2n)), where M_w is the row transfer matrix of domicule tilings of the cylinder of circumference w (see PARI program).
%F A401670 Conjecture: a(n) ~ 2*exp(4*s*n^2), where s = A401669; log(a(8)/2)/256 - s = 4.5*10^-10.
%e A401670 a(1) = 24: on the 2 X 2 torus each cell is joined to its row neighbor by 2 edges, to its column neighbor by 2 edges and to the diagonal cell by 4 edges, so a(1) = 2*2 + 2*2 + 4*4 = 24.
%o A401670 (PARI) \\ M(w): row transfer matrix of the cylinder of circumference w; a torus count is a trace.
%o A401670 R(w, c, f, t) = {my(v = []); if(c == w, return([t])); if(bittest(f, c), return(R(w, c+1, f, t))); if(c+1 < w && !bittest(f, c+1), v = concat(v, R(w, c+2, f + 2^c + 2^(c+1), t))); if(c == 0 && !bittest(f, w-1), v = concat(v, R(w, 1, f + 1 + 2^(w-1), t))); for(d = -1, 1, my(j = (c+d) % w); if(!bittest(t, j), v = concat(v, R(w, c+1, f + 2^c, t + 2^j)))); v};
%o A401670 M(w) = {my(A = matrix(2^w, 2^w)); for(f = 0, 2^w-1, my(v = R(w, 0, f, 0)); for(i = 1, #v, A[f+1, v[i]+1]++)); A};
%o A401670 a(n) = trace(M(2*n)^(2*n));
