# Written on the Wall II, Conjecture 66

The 37-vertex graph consists of twelve triangles and a hub, with one edge
from the hub to each triangle. Its forest number is 25, its complement has
unique degree mode 34, and it refutes both rounding rules and both readings
of the even mode. The comparison for the global mode includes odd degrees,
while the tie-break considers only even degrees.

The four declarations in `Challenge.lean` match the conjecture statements
from [Formal Conjectures #9452](https://github.com/google-deepmind/formal-conjectures/pull/9452).
`Definitions.lean` includes the upstream definition of the induced forest
number. `Solution.lean` proves all four refutations on Lean 4.36.0.

Made by SLIME
