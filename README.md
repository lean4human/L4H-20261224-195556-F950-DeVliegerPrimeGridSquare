# De Vlieger’s million-cell plot of Tatkiewicz’s prime neighbours

## Original statement

Number rows downwards and columns to the right, both starting at $0$. For the cell $(r,c)$ let $d=r+c$. Write the label
$$L(r,c)=\frac{d(d+1)}{2}+1+\begin{cases}c& d\equiv 0\pmod 2,\\r& d\equiv 1\pmod 2.\end{cases}$$
This puts $1$ at the upper left and reverses direction on successive antidiagonals.

For a prime label $n$, set $a(n)=-1$. For any other label, including $1$, let $a(n)$ count the neighbours whose original labels are prime. Two different cells are neighbours when their row and column numbers each differ by at most one. This includes diagonal neighbours and counts only cells of the grid.

Michael De Vlieger’s square plot in line 14 of A326406 gives a value for each of the first $1000$ rows and $1000$ columns. Read a pixel at column $c$ and row $r$ from the upper left, without rescaling. The sixteen-bit levels $0,65535,58982,52428,45875,39321$ denote $-1,0,1,2,3,4$, respectively. The claim is that for every $0\le r,c<1000$ this value equals $a(L(r,c))$. The last cell has label $1998001$ and value $1$. Prime neighbours beyond the right or lower edge of the picture still count.

The accompanying file records the square by its black pixels and the values along its right and bottom edges. The remaining clues count the adjacent black pixels. This representation preserves the full square, including zeros.

## Source or original work

Michael De Vlieger supplied both square plots for Witold Tatkiewicz’s sequence A326406. The larger plot gives the data for this question.

## Definitions and assumptions

Rows and columns range over all nonnegative integers. Sequence indices are the original positive labels. Neighbours are tested before any labels are replaced.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Prime neighbours on the square grid with alternating antidiagonals

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A326/A326406.seq

Paper 6b2b1b0e48baa47a9b8b2e76 / 7 / root

SHA-256: 0ac08c77110a09c109baef98b1789ed19bc4b4c5e1b8c359b5ec9f614458e84c

OEIS A326406, revision 34, line 14, Michael De Vlieger’s square plot of a million terms, with the rule on lines 5 to 9 and the labels on lines 17 to 23

%N A326406 Minesweeper sequence of positive integers arranged on a 2D grid along a triangular maze.
%C A326406 Write positive integers on a 2D grid starting with 1 in the top left corner and continue along the triangular maze as in A056023.
%C A326406 Replace each prime with -1 and each nonprime with the number of primes in adjacent grid cells around it.
%C A326406 n is replaced by a(n).
%C A326406 This sequence treats prime numbers as "mines" and fills gaps according to the rules of the classic Minesweeper game.
%C A326406 a(n) < 5 (conjectured).
%C A326406 Set of n such that a(n) = 4 is unbounded (conjectured).
%H A326406 Michael De Vlieger, <a href="/A326406/b326406.txt">Table of n, a(n) for n = 1..11325</a> (150 antidiagonals).
%H A326406 Michael De Vlieger, <a href="/A326406/a326406.png">Minesweeper-style graph</a> read along original mapping, replacing -1 with a "mine", and 0 with blank space.
%H A326406 Michael De Vlieger, <a href="/A326406/a326406_1.png">Square plot of a million terms</a> read along original mapping, with black indicating a prime and levels of gray commensurate to a(n).
%H A326406 Witold Tatkiewicz, <a href="https://pastebin.com/1auXQnuZ">Java program</a>
%H A326406 Wikipedia, <a href="https://en.wikipedia.org/wiki/Minesweeper_(video_game)">Minesweeper game</a>
%e A326406 Consider positive integers placed on the plane along a triangular maze:
%e A326406    1  2  6  7 15 16 ...
%e A326406    3  5  8 14 17 ...
%e A326406    4  9 13 18 ...
%e A326406   10 12 19 ...
%e A326406   11 20 ...
%e A326406   21 ...
