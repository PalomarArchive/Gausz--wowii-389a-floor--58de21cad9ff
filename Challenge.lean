module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II, Conjecture 389a (floor variant) is false

Graffiti.pc Conjecture 389a (E. DeLaViña, *Written on the Wall II*) states that for a simple
connected graph $G$ on $n > 2$ vertices
$$\gamma_2(G) \le |M| \, (q + |A_2|) - 1,$$
where

* $\gamma_2(G)$ is the 2-domination number: the minimum size of a vertex set $D$ such that every
  vertex outside $D$ has at least two neighbours in $D$;
* $|M|$ is the largest multiplicity of a value in the degree sequence;
* $q$ is the first quartile of the nondecreasing degree sequence $d_1 \le \dots \le d_n$;
* $A_2$ is the set of vertices of degree at most two.

The source does not say how the first quartile is rounded. The Google DeepMind
`formal-conjectures` repository records the statement in
`FormalConjectures/WrittenOnTheWallII/GraphConjecture389a.lean`, with a *floor* variant
`conjecture389a.variants.floor` that takes $q = d_k$ with $k = \max(1, \lfloor n/4 \rfloor)$.

This file states that the floor variant is false. The definitions below copy the meaning of
the corresponding `formal-conjectures` definitions (`SimpleGraph.IsKDominating`,
`SimpleGraph.kDominationNumber`, `degreeSequence`, `degreeSequenceMultiplicity` and the local
`sortedDegree`), so that the statement only depends on Mathlib.

The witness, given in the proof, is an 11-vertex graph (graph6 `J??FFfwt{__`) with sorted degree
sequence $1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8$. There $k = 2$, $q = d_2 = 1$, $|A_2| = 2$ and
$|M| = 2$, so the right-hand side is $2 \cdot (1 + 2) - 1 = 5$, whereas $\gamma_2 = 6$.
-/

@[expose] public section

namespace WOWII389a

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The maximum number of occurrences of any term of the degree sequence of `G`. -/
noncomputable def degreeSequenceMultiplicity (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  letI degs := degreeSequence G
  (List.max? (degs.map (fun d => degs.count d))).getD 0

/-- The $k$-th entry $d_k$ of the nondecreasing degree sequence $d_1 \le \dots \le d_n$,
for $1 \le k \le n$. -/
noncomputable def sortedDegree (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (degreeSequence G).getD (k - 1) 0

/-- **WOWII Conjecture 389a, floor variant, is false.** It is not true that every connected
finite simple graph $G$ on $n > 2$ vertices satisfies
$\gamma_2(G) \le |M| \, (d_k + |A_2|) - 1$ with $k = \max(1, \lfloor n/4 \rfloor)$. -/
theorem conjecture389a_floor_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (kDominationNumber G 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G (max 1 (Fintype.card α / 4)) + A2.card) - 1 := by
  sorry

end WOWII389a
