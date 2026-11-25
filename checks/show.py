"""Show a Maxima computation in the text.

`maxima_show(setup, expr)` prints the Maxima code as one listing, then the
value of `expr` (evaluated after `setup`) as displayed mathematics. Each
call runs a fresh Maxima process, and any Maxima error raises, so a broken
example stops the render. Check the values a listing shows with a hidden
cell, as for any other example.

`maxima_show_after(prelude, setup, expr)` does the same after first running
`prelude`, definitions that an earlier listing showed, without printing
them again.
"""

from IPython.display import Markdown, display
from maxima_tex import maxima_tex


def maxima_show_after(prelude, setup, expr, lhs=None):
    """Display `setup` and `expr` as a Maxima listing and the value of
    `expr`, evaluated after `prelude` and `setup`, as maths. `prelude` runs
    without appearing in the listing. Returns nothing, so a cell that ends
    with the call prints no stray value. Keep listing lines under 64
    characters: longer ones wrap in the PDF."""
    lines = setup.strip().splitlines() if setup.strip() else []
    listing = "\n".join(lines + [expr.strip() + ";"])
    display(Markdown(f"```maxima\n{listing}\n```"))
    full = (prelude + "\n" + setup) if prelude.strip() else setup
    tex = maxima_tex(expr, setup=full)
    display(Markdown(f"$$ {lhs + ' = ' if lhs else ''}{tex} $$"))


def maxima_show(setup, expr, lhs=None):
    """Display `setup` and `expr` as a Maxima listing and the value of
    `expr` as maths (`maxima_show_after` with no prelude)."""
    maxima_show_after("", setup, expr, lhs)
