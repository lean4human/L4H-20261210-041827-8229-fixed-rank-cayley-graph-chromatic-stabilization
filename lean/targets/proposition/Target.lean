import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-- Integer span of the columns of the Heuberger matrix. -/
private def relations {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    AddSubgroup (Fin m → ℤ) :=
  M.mulVecLin.range.toAddSubgroup

private abbrev Vertex {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :=
  (Fin m → ℤ) ⧸ relations M

private def generators {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    Set (Vertex M) :=
  {s | ∃ i : Fin m,
    let e := QuotientAddGroup.mk' (relations M) (Pi.single i 1)
    s = e ∨ s = -e}

/-- Whether zero occurs among the signed coordinate cosets. -/
private def HasLoops {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Prop :=
  0 ∈ generators M

private def graph {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : SimpleGraph (Vertex M) :=
  SimpleGraph.addCayley (generators M)

/-- Source bipartiteness, including the absence of loops. -/
private def IsBipartite {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Prop :=
  ¬ HasLoops M ∧ (graph M).IsBipartite

/-- Source chromatic number, with infinity assigned to looped graphs. -/
private noncomputable def chromaticNumber {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : ℕ∞ := by
  classical
  exact if HasLoops M then ⊤ else (graph M).chromaticNumber

/-- Krebs–Leyva, arXiv:2511.03028v1, Conjecture 1.2 (printed page 3). -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 0 < r →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ M : Matrix (Fin m) (Fin r) ℤ,
        (∀ i : Fin m, ∃ j : Fin r, M i j ≠ 0) →
        ¬ IsBipartite M → ¬ HasLoops M → chromaticNumber M = 3
