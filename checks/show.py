"""Show a Maxima computation in the text.

`maxima_show(setup, expr)` prints the Maxima code as one listing, then the
value of `expr` (evaluated after `setup`) as displayed mathematics. Each
call runs a fresh Maxima process, and any Maxima error raises, so a broken
example stops the render. Check the values a listing shows with a hidden
cell, as for any other example.
"""

from IPython.display import Markdown, display
from maxima_tex import maxima_tex


def maxima_show(setup, expr, lhs=None):
    """Display `setup` and `expr` as a Maxima listing and the value of
    `expr` as maths. Returns nothing, so a cell that ends with the call
    prints no stray value. Keep listing lines under 64 characters: longer
    ones wrap in the PDF."""
    lines = setup.strip().splitlines() if setup.strip() else []
    listing = "\n".join(lines + [expr.strip() + ";"])
    display(Markdown(f"```maxima\n{listing}\n```"))
    tex = maxima_tex(expr, setup=setup)
    display(Markdown(f"$$ {lhs + ' = ' if lhs else ''}{tex} $$"))
