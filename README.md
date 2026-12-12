# Written on the Wall II, Conjecture 389a (floor variant) is false

Lean 4 / Mathlib formalization of a counterexample to the floor variant of Graffiti.pc
Conjecture 389a (E. DeLaViña, *Written on the Wall II*), as recorded in the Google DeepMind
[`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) repository
(`WrittenOnTheWallII/GraphConjecture389a.lean`, `conjecture389a.variants.floor`).

The conjecture asserts that every connected graph on $n > 2$ vertices satisfies
$\gamma_2(G) \le |M|\,(q + |A_2|) - 1$. With $q = d_k$, $k = \max(1, \lfloor n/4 \rfloor)$, the
11-vertex graph with graph6 code `J??FFfwt{__` (degree sequence 1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8)
has right-hand side 5 but 2-domination number 6.

* `Challenge.lean` — the statement (with a deliberate `sorry`).
* `Solution.lean` — the proof; it uses only `propext`, `Classical.choice` and `Quot.sound`.
* `comparator.json`, `formalization.yaml` — Palomar metadata.

The witness was found by exhaustive computer search by Juan Oliver (no counterexample exists on
at most 10 vertices; see
[formal-conjectures#10188](https://github.com/google-deepmind/formal-conjectures/issues/10188)).
The Lean proof was written with assistance from Claude (Anthropic).

Build: `lake exe cache get && lake build`.
