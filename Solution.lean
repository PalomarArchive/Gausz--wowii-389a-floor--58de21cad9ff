module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II, Conjecture 389a (floor variant) is false: proof

The definitions are identical to those in `Challenge`. The counterexample is the
11-vertex graph with graph6 code `J??FFfwt{__`. Its connectivity, degree sequence and the
fact that no set of at most five vertices is 2-dominating are checked by `decide`.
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

/-- An 11-vertex counterexample to the floor variant (graph6 `J??FFfwt{__`): two pendant
vertices, degree sequence $1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8$ and $\gamma_2 = 6$. -/
abbrev floorCounterexample : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fun i j => (i.val, j.val) ∈
    [(0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7),
     (2, 8), (3, 7), (3, 8), (3, 9), (3, 10), (4, 8), (5, 9), (6, 7), (6, 9), (7, 9), (8, 9),
     (9, 10)]

instance : DecidableRel floorCounterexample.Adj := by
  unfold floorCounterexample
  infer_instance

/-- The counterexample is connected: every vertex is joined to vertex $9$ by a path of length at
most two. -/
theorem floorCounterexample_connected : floorCounterexample.Connected := by
  have h : ∀ v, floorCounterexample.Reachable 9 v := by
    have hadj : ∀ v : Fin 11, floorCounterexample.Adj 9 v ∨ v = 9 ∨ v = 2 ∨ v = 4 := by decide
    intro v
    rcases hadj v with h | rfl | rfl | rfl
    · exact h.reachable
    · rfl
    · exact (show floorCounterexample.Adj 9 6 by decide).reachable.trans
        (show floorCounterexample.Adj 6 2 by decide).reachable
    · exact (show floorCounterexample.Adj 9 8 by decide).reachable.trans
        (show floorCounterexample.Adj 8 4 by decide).reachable
  exact SimpleGraph.Connected.mk fun u v => (h u).symm.trans (h v)

/-- No set of at most five vertices 2-dominates the counterexample. -/
theorem floorCounterexample_six_le_card (D : Finset (Fin 11))
    (hD : IsKDominating floorCounterexample 2 D) : 6 ≤ D.card := by
  revert D
  unfold IsKDominating
  decide +kernel

/-- The counterexample has 2-domination number at least $6$. -/
theorem floorCounterexample_kDominationNumber : 6 ≤ kDominationNumber floorCounterexample 2 := by
  have hne : {n | ∃ D, IsKDominating floorCounterexample 2 D ∧ D.card = n}.Nonempty :=
    ⟨_, Finset.univ, by simp [IsKDominating], rfl⟩
  obtain ⟨D, hD, hc⟩ := Nat.sInf_mem hne
  unfold kDominationNumber
  rw [← hc]
  exact floorCounterexample_six_le_card D hD

/-- The sorted degree sequence of the counterexample. -/
theorem floorCounterexample_degreeSequence :
    degreeSequence floorCounterexample = [1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8] := by
  have hm : (Finset.univ.val.map fun v : Fin 11 => floorCounterexample.degree v) =
      (([1, 1, 3, 3, 4, 4, 5, 5, 6, 6, 8] : List ℕ) : Multiset ℕ) := by
    decide
  unfold degreeSequence
  rw [hm, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by decide)

/-- **WOWII Conjecture 389a, floor variant, is false.** -/
theorem conjecture389a_floor_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
      (kDominationNumber G 2 : ℤ) ≤ degreeSequenceMultiplicity G *
        (sortedDegree G (max 1 (Fintype.card α / 4)) + A2.card) - 1 := by
  intro h
  have hb := h (Fin 11) floorCounterexample floorCounterexample_connected (by simp)
  have hM : degreeSequenceMultiplicity floorCounterexample = 2 := by
    unfold degreeSequenceMultiplicity
    rw [floorCounterexample_degreeSequence]
    decide
  have hq : sortedDegree floorCounterexample (max 1 (Fintype.card (Fin 11) / 4)) = 1 := by
    unfold sortedDegree
    rw [floorCounterexample_degreeSequence]
    decide
  have hA : (Finset.univ.filter fun v => floorCounterexample.degree v ≤ 2).card = 2 := by
    decide
  simp only [hM, hq, hA] at hb
  have := floorCounterexample_kDominationNumber
  omega

end WOWII389a
