# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    De Vlieger’s million-cell plot of Tatkiewicz’s prime neighbours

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
