module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Int.Interval
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

namespace Arxiv260915873

/-!
# Local Measures of Interval Edge-Uncolorability

We disprove Problem 6.6 (for weak local deficiency), resolve Problem 6.1, and establish exact
closed forms and explicit extremal constructions for Problems 6.2, 6.3, and 6.4 of
Carl Johan Casselgren and Petros A. Petrosyan (`arXiv:2609.15873`).
-/

open Finset in
/-- An assignment `f : Sym2 V → ℤ` is a proper integer edge coloring of `G` if any two distinct
edges of `G` sharing an endpoint receive distinct colors. -/
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (f : Sym2 V → ℤ) : Prop :=
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∀ ⦃v : V⦄, v ∈ e₁ → v ∈ e₂ → f e₁ ≠ f e₂

/-- The set of colors appearing on edges of `G` incident with vertex `v` under `f`. -/
def incidentColors {V : Type*} (G : SimpleGraph V) (f : Sym2 V → ℤ) (v : V) : Set ℤ :=
  {c : ℤ | ∃ u : V, G.Adj v u ∧ f s(v, u) = c}

/-- A set `A` of integers is an interval of integers if every integer between any two elements
of `A` belongs to `A`. -/
def IsIntInterval (A : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ x : ℤ, a ≤ x → x ≤ b → x ∈ A

/-- A graph `G` is interval edge colorable if it admits a proper integer edge coloring under
which every vertex incident color set is an interval of integers. -/
def IsIntervalColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧ ∀ v : V, IsIntInterval (incidentColors G f v)

/-- The supergraph of `G` obtained by attaching `p v` new degree-`1` pendant vertices (and edges)
at each vertex `v : V`. -/
def addPendants {V : Type*} (G : SimpleGraph V) (p : V → ℕ) :
    SimpleGraph (V ⊕ (Σ v : V, Fin (p v))) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr w => u = w.1
    | Sum.inr w, Sum.inl u => u = w.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inl _, Sum.inl _ => fun h => h.symm
    | Sum.inl _, Sum.inr _ => id
    | Sum.inr _, Sum.inl _ => id
    | Sum.inr _, Sum.inr _ => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl u => G.loopless.irrefl u
      | Sum.inr _ => id⟩

/-- The (interval coloring) deficiency `def(G)` of a finite graph `G`: the minimum total number
of pendant edges whose addition to `G` yields an interval edge colorable graph. -/
noncomputable def deficiency {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ p : V → ℕ, (∑ v : V, p v) = k ∧ IsIntervalColorable (addPendants G p)}

/-- The local deficiency `def_loc(G)` of a graph `G`: the smallest `k` such that adding at most
`k` pendant edges at every vertex of `G` yields an interval edge colorable graph. -/
noncomputable def localDef {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ p : V → ℕ, (∀ v : V, p v ≤ k) ∧ IsIntervalColorable (addPendants G p)}

/-- A set `A` of integers has weak local deficiency at most `k` if every block of `k + 1`
consecutive integers bounded between elements of `A` intersects `A`. -/
def SetWeakLocalDefLe (A : Set ℤ) (k : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ x : ℤ, a ≤ x → x + (k : ℤ) < b → ∃ c ∈ A, x ≤ c ∧ c ≤ x + (k : ℤ)

/-- The weak local deficiency `def_wloc(G)` of a graph `G`: the minimum `k` over all proper
integer edge colorings `f` of `G` such that every vertex incident color set `f(v)` has weak
local deficiency at most `k`. -/
noncomputable def weakLocalDef {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
    ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) k}

/-- The number of missing integers strictly inside the convex hull `[min A, max A]` of a finite
set `A` of integers (`0` when `A` is empty). -/
def finsetLocalDef (A : Finset ℤ) : ℕ :=
  if h : A.Nonempty then (A.max' h - A.min' h + 1).toNat - A.card else 0

/-- The finite incident color set of a vertex `v` in a finite graph `G` with decidable adjacency. -/
def incidentColorFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ℤ) (v : V) : Finset ℤ :=
  (G.neighborFinset v).image (fun u => f s(v, u))

/-- Disjoint union of two simple graphs `G₁` and `G₂` on `V₁ ⊕ V₂`. -/
def graphDisjointUnion {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G₁.Adj u v
    | Sum.inr u, Sum.inr v => G₂.Adj u v
    | Sum.inl _, Sum.inr _ => False
    | Sum.inr _, Sum.inl _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inl _, Sum.inl _ => fun h => h.symm
    | Sum.inr _, Sum.inr _ => fun h => h.symm
    | Sum.inl _, Sum.inr _ => id
    | Sum.inr _, Sum.inl _ => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl u => G₁.loopless.irrefl u
      | Sum.inr u => G₂.loopless.irrefl u⟩

/-- A graph `G` is complete multipartite if its vertex set admits a partition into `r >= 1`
nonempty parts such that two vertices are adjacent if and only if they lie in distinct parts. -/
def IsCompleteMultipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (part : V → Fin r), 1 ≤ r ∧ Function.Surjective part ∧
    ∀ u v : V, G.Adj u v ↔ part u ≠ part v

/-- The explicit complete multipartite graph on `Σ s : Fin r, Fin (sz s)` with parts of sizes
`sz 0, ..., sz (r - 1)`. -/
def completeMultipartiteGraph {r : ℕ} (sz : Fin r → ℕ) :
    SimpleGraph (Σ s : Fin r, Fin (sz s)) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- Maximum weak local deficiency over all simple graphs of maximum degree `Delta`. -/
noncomputable def maxWeakLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.maxDegree = Delta ∧ weakLocalDef G = k}

/-- Maximum local deficiency over all simple graphs of maximum degree `Delta`. -/
noncomputable def maxLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.maxDegree = Delta ∧ localDef G = k}

/-- Maximum weak local deficiency over all connected simple bipartite graphs of maximum degree
`Delta`. -/
noncomputable def maxBipWeakLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsBipartite ∧ G.maxDegree = Delta ∧ weakLocalDef G = k}

/-- Maximum local deficiency over all connected simple bipartite graphs of maximum degree
`Delta`. -/
noncomputable def maxBipLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsBipartite ∧ G.maxDegree = Delta ∧ localDef G = k}

/-- Maximum weak local deficiency over all simple graphs of order `N`. -/
noncomputable def maxWeakLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), weakLocalDef G = k}

/-- Maximum local deficiency over all simple graphs of order `N`. -/
noncomputable def maxLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), localDef G = k}

/-- Maximum weak local deficiency over all connected simple bipartite graphs of order `N`. -/
noncomputable def maxBipWeakLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.IsBipartite ∧ weakLocalDef G = k}

/-- Maximum local deficiency over all connected simple bipartite graphs of order `N`. -/
noncomputable def maxBipLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.IsBipartite ∧ localDef G = k}

/-- The number of leaves (vertices of degree `1`) of a finite graph `T`. -/
def leafCount {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter fun v : V => T.degree v = 1).card

/-- The parameter `M(T)` for a finite tree `T`: the maximum, over all simple paths `P` in `T`,
of the number of edges of `T` having at least one endpoint on `P`. -/
noncomputable def maxPathIncidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  sSup {m : ℕ | ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧
    (T.edgeFinset.filter fun e => ∃ w ∈ p.support, w ∈ e).card = m}

/-- The generalized Hertz graph `T~` obtained from `T` by adjoining one new apex vertex adjacent
precisely to every leaf (degree-`1` vertex) of `T`. -/
def generalizedHertzGraph {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some v => T.Adj u v
    | none, some v => T.degree v = 1
    | some v, none => T.degree v = 1
    | none, none => False
  symm := ⟨fun x y =>
    match x, y with
    | some _, some _ => fun h => h.symm
    | none, some _ => id
    | some _, none => id
    | none, none => id⟩
  loopless := ⟨fun x =>
      match x with
      | some u => T.loopless.irrefl u
      | none => id⟩

/-- The balanced rooted ternary tree `T_{3, h}` of height `h`, whose vertices are finite ternary
words of length at most `h` (`Σ d : Fin (h + 1), Fin d → Fin 3`), with each word of length
`d + 1` adjacent to its length-`d` prefix. -/
def balancedTernaryTree (h : ℕ) :
    SimpleGraph (Σ d : Fin (h + 1), Fin d.1 → Fin 3) where
  Adj x y :=
    (∃ hd : x.1.1 + 1 = y.1.1, ∀ i : Fin x.1.1, x.2 i = y.2 ⟨i.1, hd ▸ Nat.lt_succ_of_lt i.2⟩) ∨
    (∃ hd : y.1.1 + 1 = x.1.1, ∀ i : Fin y.1.1, y.2 i = x.2 ⟨i.1, hd ▸ Nat.lt_succ_of_lt i.2⟩)
  symm := ⟨fun _ _ hxy => hxy.symm⟩
  loopless := ⟨fun x hx => hx.elim (fun ⟨hd, _⟩ => Nat.succ_ne_self x.1.1 hd)
    (fun ⟨hd, _⟩ => Nat.succ_ne_self x.1.1 hd)⟩

/-- The projective-plane bipartite apex graph `Pi_q` associated with a finite field `F`: points
are 1-dimensional rays in `F^3` (encoded as normalized nonzero triples), lines are dual rays,
point `p` is adjacent to line `l` when their dot product vanishes, and apex `u_0` is adjacent to
every point. -/
def projPlaneNormVec (F : Type*) [Zero F] [One F] (v : Fin 3 → F) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

/-- The bipartite incidence-plus-apex graph `Pi_F` of the Desarguesian projective plane `PG(2, F)`
with a single apex vertex joined to every point of `PG(2, F)`. -/
def projPlaneApexGraph (F : Type*) [Semiring F] :
    SimpleGraph (Unit ⊕ {v : Fin 3 → F // projPlaneNormVec F v} ⊕
      {l : Fin 3 → F // projPlaneNormVec F l}) where
  Adj x y := match x, y with
    | Sum.inl (), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl () => True
    | Sum.inr (Sum.inl p), Sum.inr (Sum.inr l) =>
        p.1 0 * l.1 0 + p.1 1 * l.1 1 + p.1 2 * l.1 2 = 0
    | Sum.inr (Sum.inr l), Sum.inr (Sum.inl p) =>
        p.1 0 * l.1 0 + p.1 1 * l.1 1 + p.1 2 * l.1 2 = 0
    | _, _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inl (), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inl _), Sum.inl () => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => id
    | Sum.inl (), Sum.inl () => id
    | Sum.inl (), Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inl () => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl () => id
      | Sum.inr (Sum.inl _) => id
      | Sum.inr (Sum.inr _) => id⟩

/-- Malafiejski's symmetric rosette `Delta_{r, r, r}` on `4 + 3 * r` vertices: four hub vertices
`u_0, u_1, u_2, u_3` and three families of `r` degree-`3` vertices joined respectively to
`{u_0, u_1, u_2}`, `{u_0, u_2, u_3}`, and `{u_0, u_3, u_1}`. -/
def malafiejskiGraph (r : ℕ) : SimpleGraph (Fin 4 ⊕ (Fin 3 × Fin r)) where
  Adj x y := match x, y with
    | Sum.inl h, Sum.inr (g, _) =>
        h.1 = 0 ∨ h.1 = g.1 + 1 ∨ h.1 = (g.1 + 1) % 3 + 1
    | Sum.inr (g, _), Sum.inl h =>
        h.1 = 0 ∨ h.1 = g.1 + 1 ∨ h.1 = (g.1 + 1) % 3 + 1
    | _, _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inl _, Sum.inr _ => id
    | Sum.inr _, Sum.inl _ => id
    | Sum.inl _, Sum.inl _ => id
    | Sum.inr _, Sum.inr _ => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl _ => id
      | Sum.inr _ => id⟩

/-- Hertz's bipartite graph `H_{p, q}` on `2 + p + p * q` vertices: root `a` (false), apex `d`
(true), branch vertices `b_i` (`i : Fin p`), and bridge vertices `c_{i, j}` (`(i, j)`), with
edges `a b_i`, `b_i c_{i, j}`, and `d c_{i, j}`. -/
def hertzGraph (p q : ℕ) : SimpleGraph (Bool ⊕ Fin p ⊕ (Fin p × Fin q)) where
  Adj x y := match x, y with
    | Sum.inl false, Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl false => True
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (i', _)) => i = i'
    | Sum.inr (Sum.inr (i', _)), Sum.inr (Sum.inl i) => i = i'
    | Sum.inl true, Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inl true => True
    | _, _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inl false, Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inl _), Sum.inl false => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => id
    | Sum.inl true, Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inl true => id
    | Sum.inl true, Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inl _), Sum.inl true => id
    | Sum.inl false, Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inl false => id
    | Sum.inl false, Sum.inl false => id
    | Sum.inl false, Sum.inl true => id
    | Sum.inl true, Sum.inl false => id
    | Sum.inl true, Sum.inl true => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl false => id
      | Sum.inl true => id
      | Sum.inr (Sum.inl _) => id
      | Sum.inr (Sum.inr _) => id⟩

/-- The subdivided-biclique apex graph `K_{a, b}^` on `1 + a + b + a * b` vertices: obtained by
subdividing every edge `(i, j)` of `K_{a, b}` with a midpoint `m_{i, j}` and joining a single
apex vertex `u_0` to all `a * b` midpoints. Connected, simple, and bipartite of maximum degree
`a * b` (for `a, b >= 1` with `a * b >= max a b`). -/
def subdividedBicliqueApex (a b : ℕ) :
    SimpleGraph (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin a × Fin b)) where
  Adj x y := match x, y with
    | Sum.inl (), Sum.inr (Sum.inr (Sum.inr _)) => True
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl () => True
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (i', _))) => i = i'
    | Sum.inr (Sum.inr (Sum.inr (i', _))), Sum.inr (Sum.inl i) => i = i'
    | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inr (Sum.inr (_, j'))) => j = j'
    | Sum.inr (Sum.inr (Sum.inr (_, j'))), Sum.inr (Sum.inr (Sum.inl j)) => j = j'
    | _, _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inl (), Sum.inr (Sum.inr (Sum.inr _)) => id
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl () => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inr _)) => id
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr _)) => id
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inl _)) => id
    | Sum.inl (), Sum.inl () => id
    | Sum.inl (), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inl _), Sum.inl () => id
    | Sum.inl (), Sum.inr (Sum.inr (Sum.inl _)) => id
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl () => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inl _)) => id
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inl _)) => id
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inr _)) => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl () => id
      | Sum.inr (Sum.inl _) => id
      | Sum.inr (Sum.inr (Sum.inl _)) => id
      | Sum.inr (Sum.inr (Sum.inr _)) => id⟩

/-- A duad of `Fin 6`: a `2`-element subset of `Fin 6` (there are `15` duads). -/
abbrev Duad6 : Type := {s : Finset (Fin 6) // s.card = 2}

/-- A syntheme of `Fin 6`: a partition of `Fin 6` into `3` pairwise disjoint duads (there are
`15` synthemes). -/
abbrev Syntheme6 : Type :=
  {P : Finset (Finset (Fin 6)) //
    P.card = 3 ∧ (∀ s ∈ P, s.card = 2) ∧ ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t}

/-- The partial-apex Tutte-Coxeter graph of order `31` and maximum degree `28`: the `30`-vertex
cubic girth-`8` diameter-`4` Levi incidence graph of the Cremona-Richmond generalized quadrangle
`GQ(2, 2)` (duads adjacent to containing synthemes) together with one apex vertex adjacent to
`28` of the `30` vertices (all `15` synthemes and the `13` duads distinct from `{0, 1}` and
`{0, 2}`). -/
def tutteCoxeterPartialApex : SimpleGraph (Unit ⊕ Duad6 ⊕ Syntheme6) where
  Adj x y := match x, y with
    | Sum.inr (Sum.inl d), Sum.inr (Sum.inr P) => d.1 ∈ P.1
    | Sum.inr (Sum.inr P), Sum.inr (Sum.inl d) => d.1 ∈ P.1
    | Sum.inl (), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inl () => True
    | Sum.inl (), Sum.inr (Sum.inl d) => d.1 ≠ ({0, 1} : Finset (Fin 6)) ∧
        d.1 ≠ ({0, 2} : Finset (Fin 6))
    | Sum.inr (Sum.inl d), Sum.inl () => d.1 ≠ ({0, 1} : Finset (Fin 6)) ∧
        d.1 ≠ ({0, 2} : Finset (Fin 6))
    | _, _ => False
  symm := ⟨fun x y =>
    match x, y with
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => id
    | Sum.inl (), Sum.inr (Sum.inr _) => id
    | Sum.inr (Sum.inr _), Sum.inl () => id
    | Sum.inl (), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inl _), Sum.inl () => id
    | Sum.inl (), Sum.inl () => id
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => id
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => id⟩
  loopless := ⟨fun x =>
      match x with
      | Sum.inl () => id
      | Sum.inr (Sum.inl _) => id
      | Sum.inr (Sum.inr _) => id⟩

private lemma h_02 {V : Type*} (G : SimpleGraph V) (f : Sym2 V → ℤ) :
    IsProperEdgeColoring G f ↔
      ∀ (v u₁ u₂ : V), G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ u₂ → f s(v, u₁) ≠ f s(v, u₂) := by
  constructor
  · intro hf v u₁ u₂ h₁ h₂ hne
    refine hf h₁ h₂ (fun he => hne ?_) (Sym2.mem_mk_left v u₁) (Sym2.mem_mk_left v u₂)
    rcases Sym2.eq_iff.1 he with ⟨_, h⟩ | ⟨hvu, _⟩
    · exact h
    · exact (G.ne_of_adj h₂ hvu).elim
  · intro hf e₁ e₂ he₁ he₂ hne v hv₁ hv₂
    rcases Sym2.mem_iff_exists.1 hv₁ with ⟨u₁, rfl⟩; rcases Sym2.mem_iff_exists.1 hv₂ with ⟨u₂, rfl⟩
    exact hf v u₁ u₂ he₁ he₂ (fun h => hne (h ▸ rfl))
private lemma h_40 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Sym2 V → ℤ) (v : V) (c : ℤ) :
    c ∈ incidentColorFinset G f v ↔ c ∈ incidentColors G f v := by
  simp only [incidentColorFinset, Finset.mem_image, SimpleGraph.mem_neighborFinset, incidentColors,
    Set.mem_ofPred_eq]
open SimpleGraph in
private lemma card_icf {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : Sym2 V → ℤ} (hf : IsProperEdgeColoring G f) (v : V) :
    (incidentColorFinset G f v).card = G.degree v := by
  rw [incidentColorFinset, Finset.card_image_of_injOn, card_neighborFinset_eq_degree]
  intro u₁ hu₁ u₂ hu₂ heq
  by_contra hne
  exact (h_02 G f).1 hf v u₁ u₂
    ((mem_neighborFinset ..).1 hu₁)
      ((mem_neighborFinset ..).1 hu₂) hne heq
private lemma h_21 (A : Finset ℤ) (h : A.Nonempty) :
    (Finset.Icc (A.min' h) (A.max' h) \ A).card = finsetLocalDef A := by
  have hsub : A ⊆ Finset.Icc (A.min' h) (A.max' h) := fun x hx =>
    Finset.mem_Icc.2 ⟨A.min'_le x hx, A.le_max' x hx⟩
  have hle : A.min' h ≤ A.max' h := A.min'_le _ (A.max'_mem h)
  rw [Finset.card_sdiff_of_subset hsub, Int.card_Icc, finsetLocalDef, dif_pos h]
  omega
private lemma h_20 (A : Finset ℤ) :
    finsetLocalDef A = 0 ↔ IsIntInterval (A : Set ℤ) := by
  by_cases h : A.Nonempty
  · rw [← h_21 A h, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; constructor
    · intro hsub a ha b hb x hax hxb
      exact hsub (Finset.mem_Icc.2 ⟨(A.min'_le a ha).trans hax, hxb.trans (A.le_max' b hb)⟩)
    · intro hint x hx
      rcases Finset.mem_Icc.1 hx with ⟨h₁, h₂⟩; exact hint _ (A.min'_mem h) _ (A.max'_mem h) x h₁ h₂
  · rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
    simp [finsetLocalDef, IsIntInterval]
private lemma h_45 {A : Finset ℤ} {lo hi : ℤ}
    (hsub : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) (hlo : lo ≤ hi + 1) :
    finsetLocalDef A ≤ (hi - lo + 1).toNat - A.card := by
  by_cases h : A.Nonempty
  · have hmin : lo ≤ A.min' h := (hsub _ (A.min'_mem h)).1
    have hmax : A.max' h ≤ hi := (hsub _ (A.max'_mem h)).2; rw [finsetLocalDef, dif_pos h]; omega
  · simp [finsetLocalDef, h]
open Finset in
private lemma h_13 (A : Finset ℤ) {k : ℕ}
    (hk : finsetLocalDef A ≤ k) : SetWeakLocalDefLe (A : Set ℤ) k := by
  intro a ha b hb x hax hxb
  by_contra hmiss
  have hne : A.Nonempty := ⟨a, ha⟩
  have hsub : Finset.Icc x (x + (k : ℤ)) ⊆ Finset.Icc (A.min' hne) (A.max' hne) \ A := by
    intro y hy; rcases mem_Icc.1 hy with ⟨hy₁, hy₂⟩
    refine mem_sdiff.2 ⟨mem_Icc.2
      ⟨(A.min'_le a ha).trans (hax.trans hy₁),
       hy₂.trans ((le_of_lt hxb).trans (A.le_max' b hb))⟩, ?_⟩
    intro hyA; exact hmiss ⟨y, hyA, hy₁, hy₂⟩
  have hc := card_le_card hsub
  rw [Int.card_Icc, h_21 A hne] at hc
  omega
private lemma h_33 {A : Set ℤ} {k₁ k₂ : ℕ} (h : SetWeakLocalDefLe A k₁)
    (hle : k₁ ≤ k₂) : SetWeakLocalDefLe A k₂ := by
  intro a ha b hb x hax hxb
  rcases h a ha b hb x hax (by omega) with ⟨c, hc, h₁, h₂⟩
  exact ⟨c, hc, h₁, by omega⟩
private lemma h_50 (A : Set ℤ) :
    SetWeakLocalDefLe A 0 ↔ IsIntInterval A := by
  constructor
  · intro h a ha b hb x hax hxb; by_cases hlt : x < b
    · rcases h a ha b hb x hax (by simpa using hlt) with ⟨c, hc, h₁, h₂⟩
      have hcx : c = x := by omega
      exact hcx ▸ hc
    · have hxb' : x = b := by omega
      exact hxb' ▸ hb
  · intro h a ha b hb x hax hxb; exact ⟨x, h a ha b hb x hax (by omega), le_rfl, by omega⟩
open Finset in
private lemma h_07 {A : Finset ℤ} {k : ℕ}
    (hw : SetWeakLocalDefLe (A : Set ℤ) k) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) :
    b - a ≤ ((k : ℤ) + 1) * ((A.card : ℤ) - 1) := by
  have haux : ∀ (n : ℕ) (S : Finset ℤ), S.card = n → SetWeakLocalDefLe (S : Set ℤ) k →
      ∀ u ∈ S, ∀ v ∈ S, v - u ≤ ((k : ℤ) + 1) * ((n : ℤ) - 1) := by
    intro n
    induction n with
    | zero =>
      intro S hS _ u hu; exact absurd (card_pos.2 ⟨u, hu⟩) (by omega)
    | succ m ih =>
      intro S hS hSw u hu v hv; have hne : S.Nonempty := ⟨u, hu⟩
      let lo := S.min' hne; have hlo : lo ∈ S := S.min'_mem hne
      have hulo : lo ≤ u := S.min'_le u hu; by_cases hm : m = 0
      · have hcard1 : S.card = 1 := by omega
        rcases Finset.card_eq_one.1 hcard1 with ⟨z, rfl⟩; simp only [mem_singleton] at hu hv
        subst hu hv; simp
      · let S' := S.erase lo; have hS'card : S'.card = m := by
          rw [card_erase_of_mem hlo, hS]; omega
        have hS'ne : S'.Nonempty := card_pos.1 (by omega); let lo2 := S'.min' hS'ne
        have hlo2S' : lo2 ∈ S' := S'.min'_mem hS'ne
        have hlo2S : lo2 ∈ S := Finset.mem_of_mem_erase hlo2S'
        have hstep : lo2 - lo ≤ (k : ℤ) + 1 := by
          by_contra hgt
          rcases hSw lo hlo lo2 hlo2S (lo + 1) (by omega) (by omega) with ⟨c, hc, hc₁, hc₂⟩
          have hcne : c ≠ lo := by omega
          have hcS' : c ∈ S' := mem_erase.2 ⟨hcne, hc⟩; have : lo2 ≤ c := S'.min'_le c hcS'
          omega
        have hS'w : SetWeakLocalDefLe (S' : Set ℤ) k := by
          intro p hp q hq x hpx hxq
          rcases hSw p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) x hpx hxq
            with ⟨c, hc, hc₁, hc₂⟩
          have hlp : lo < p := lt_of_le_of_ne (S.min'_le p (Finset.mem_of_mem_erase hp))
            (Finset.ne_of_mem_erase hp).symm
          exact ⟨c, mem_erase.2 ⟨by omega, hc⟩, hc₁, hc₂⟩
        by_cases hvl : v = lo
        · have hle0 : v - u ≤ 0 := by have := S.min'_le u hu; omega
          exact hle0.trans (mul_nonneg (by omega) (by simp))
        · have hvS' : v ∈ S' := mem_erase.2 ⟨hvl, hv⟩
          have hih := ih S' hS'card hS'w lo2 hlo2S' v hvS'
          have hcalc : v - u ≤ (lo2 - lo) + (v - lo2) := by omega
          have hrhs : ((k : ℤ) + 1) + ((k : ℤ) + 1) * ((m : ℤ) - 1) =
              ((k : ℤ) + 1) * (((m + 1 : ℕ) : ℤ) - 1) := by push_cast; ring
          omega
  exact haux A.card A rfl hw a ha b hb
private lemma h_75 {A : Finset ℤ} {k : ℕ}
    (hw : SetWeakLocalDefLe (A : Set ℤ) k) {s x y : ℤ}
    (hA : A = {s, x, y}) : min x y ≤ s + (k : ℤ) + 1 := by
  by_contra hgt
  have hx : s + 1 + (k : ℤ) < x := by
    rcases le_total x y with h | h
    · rw [min_eq_left h] at hgt; omega
    · rw [min_eq_right h] at hgt; omega
  have hy : s + 1 + (k : ℤ) < y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h] at hgt; omega
    · rw [min_eq_right h] at hgt; omega
  have hsA : s ∈ A := by rw [hA]; simp
  have hxA : x ∈ A := by rw [hA]; simp
  rcases hw s hsA x hxA (s + 1) (by omega) hx with ⟨c, hc, hc₁, hc₂⟩
  rw [hA] at hc
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> omega
private lemma h_76 {A : Finset ℤ} {k : ℕ}
    (hw : SetWeakLocalDefLe (A : Set ℤ) k) {t x y : ℤ}
    (hA : A = {t, x, y}) : t - ((k : ℤ) + 1) ≤ max x y := by
  by_contra hlt
  have hx : x + (k : ℤ) < t - 1 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h] at hlt; omega
    · rw [max_eq_left h] at hlt; omega
  have hy : y + (k : ℤ) < t - 1 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h] at hlt; omega
    · rw [max_eq_left h] at hlt; omega
  have htA : t ∈ A := by rw [hA]; simp
  have hxA : x ∈ A := by rw [hA]; simp
  rcases hw x hxA t htA (t - 1 - (k : ℤ)) (by omega) (by omega) with ⟨c, hc, hc₁, hc₂⟩
  rw [hA] at hc
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl <;> omega
open Finset in
private lemma h_08 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → ℕ) :
    IsIntervalColorable (addPendants G p) ↔
      ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
        ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ p v := by
  classical
  constructor
  · rintro ⟨F, hFprop, hFint⟩
    let f : Sym2 V → ℤ := fun e => F (e.map Sum.inl); have hf : IsProperEdgeColoring G f := by
      rw [h_02]
      intro v u₁ u₂ h₁ h₂ hne; exact (h_02 (addPendants G p) F).1 hFprop
        (Sum.inl v) (Sum.inl u₁) (Sum.inl u₂) h₁ h₂ (fun h => hne (Sum.inl.inj h))
    refine ⟨f, hf, fun v => ?_⟩
    set A := incidentColorFinset G f v
    by_cases hne : A.Nonempty
    · let miss : Finset ℤ := Finset.Icc (A.min' hne) (A.max' hne) \ A
      have hmiss_card : miss.card = finsetLocalDef A := h_21 A hne
      have hmap : ∀ c ∈ miss, ∃ i : Fin (p v), F s(Sum.inl v, Sum.inr ⟨v, i⟩) = c := by
        intro c hc; rcases mem_sdiff.1 hc with ⟨hcI, hcA⟩
        rcases mem_Icc.1 hcI with ⟨h₁, h₂⟩
        rcases (h_40 G f v _).1 (A.min'_mem hne) with ⟨u₁, hu₁, hcu₁⟩
        rcases (h_40 G f v _).1 (A.max'_mem hne) with ⟨u₂, hu₂, hcu₂⟩
        have hcF : c ∈ incidentColors (addPendants G p) F (Sum.inl v) :=
          hFint (Sum.inl v) _ ⟨Sum.inl u₁, hu₁, hcu₁⟩ _ ⟨Sum.inl u₂, hu₂, hcu₂⟩ c h₁ h₂
        rcases hcF with ⟨w, hw, hcw⟩; cases w with
        | inl u =>
          exact absurd ((h_40 G f v c).2 ⟨u, hw, hcw⟩) hcA
        | inr q =>
          rcases q with ⟨v', i⟩; dsimp [addPendants] at hw; subst hw; exact ⟨i, hcw⟩
      let idx : {c : ℤ // c ∈ miss} → Fin (p v) := fun c => Classical.choose (hmap c.1 c.2)
      have hinj : Function.Injective idx := by
        intro c₁ c₂ h; have h₁ := Classical.choose_spec (hmap c₁.1 c₁.2)
        have h₂ := Classical.choose_spec (hmap c₂.1 c₂.2); exact Subtype.ext (h₁.symm.trans
          ((congrArg (fun j => F s(Sum.inl v, Sum.inr ⟨v, j⟩)) h).trans h₂))
      have hle := Fintype.card_le_of_injective idx hinj
      rw [Fintype.card_coe, Fintype.card_fin, hmiss_card] at hle; exact hle
    · simp [finsetLocalDef, hne]
  · rintro ⟨f, hf, hle⟩
    have hfill : ∀ v : V, ∃ g : Fin (p v) → ℤ, Function.Injective g ∧
        (∀ i, g i ∉ incidentColorFinset G f v) ∧
        IsIntInterval ((incidentColorFinset G f v : Set ℤ) ∪ Set.range g) := by
      intro v
      set A := incidentColorFinset G f v
      by_cases hne : A.Nonempty
      · let miss : Finset ℤ := Finset.Icc (A.min' hne) (A.max' hne) \ A
        have hmcard : miss.card = finsetLocalDef A := h_21 A hne
        have hmp : miss.card ≤ p v := hmcard ▸ hle v
        let eMiss : Fin miss.card ≃ {c : ℤ // c ∈ miss} :=
          (Fintype.card_coe miss ▸ Fintype.equivFin _).symm
        let hi := A.max' hne; let g : Fin (p v) → ℤ := fun i =>
          if h : i.1 < miss.card then (eMiss ⟨i.1, h⟩).1
          else hi + 1 + ((i.1 - miss.card : ℕ) : ℤ)
        have hg_lt : ∀ {i : Fin (p v)} (h : i.1 < miss.card), g i ≤ hi := by
          intro i h; have hm := (eMiss ⟨i.1, h⟩).2
          simpa [g, h] using (mem_Icc.1 (mem_sdiff.1 hm).1).2
        have hginj : Function.Injective g := by
          intro i j hij; by_cases hi₁ : i.1 < miss.card <;> by_cases hj₁ : j.1 < miss.card
          · simp only [g, dif_pos hi₁, dif_pos hj₁] at hij
            have he := eMiss.injective (Subtype.ext hij); exact Fin.ext (Fin.mk.inj he)
          · have h₁ : g i ≤ hi := hg_lt hi₁
            have h₂ : hi < g j := by dsimp [g]; rw [dif_neg hj₁]; omega
            omega
          · have h₂ : g j ≤ hi := hg_lt hj₁
            have h₁ : hi < g i := by dsimp [g]; rw [dif_neg hi₁]; omega
            omega
          · simp only [g, dif_neg hi₁, dif_neg hj₁] at hij; exact Fin.ext (by omega)
        have hgdisj : ∀ i, g i ∉ A := by
          intro i; by_cases hi₁ : i.1 < miss.card
          · have hm := (eMiss ⟨i.1, hi₁⟩).2
            simpa [g, hi₁] using (mem_sdiff.1 hm).2
          · simp only [g, dif_neg hi₁]; intro hmem; have := A.le_max' _ hmem; omega
        have huni : (A : Set ℤ) ∪ Set.range g =
            {x : ℤ | A.min' hne ≤ x ∧ x ≤ hi + ((p v - miss.card : ℕ) : ℤ)} := by
          ext x; simp only [Set.mem_union, Finset.mem_coe, Set.mem_range, Set.mem_ofPred_eq]
          constructor
          · rintro (hxA | ⟨i, rfl⟩)
            · exact ⟨A.min'_le x hxA, (A.le_max' x hxA).trans (by omega)⟩
            · by_cases hi₁ : i.1 < miss.card
              · have hm := (mem_Icc.1 (mem_sdiff.1 (eMiss ⟨i.1, hi₁⟩).2).1)
                simp only [g, dif_pos hi₁]; exact ⟨hm.1, hm.2.trans (by omega)⟩
              · simp only [g, dif_neg hi₁]
                exact ⟨(A.min'_le _ (A.max'_mem hne)).trans (by omega), by omega⟩
          · rintro ⟨hx₁, hx₂⟩
            by_cases hxA : x ∈ A
            · exact Or.inl hxA
            · right; by_cases hxhi : x ≤ hi
              · have hxm : x ∈ miss := mem_sdiff.2 ⟨mem_Icc.2 ⟨hx₁, hxhi⟩, hxA⟩
                let k := eMiss.symm ⟨x, hxm⟩; refine ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 hmp⟩, ?_⟩
                simp [g, k.2, k]
              · let t : ℕ := (x - hi - 1).toNat
                have ht : t < p v - miss.card := by omega
                refine ⟨⟨miss.card + t, by omega⟩, ?_⟩
                have hnl : ¬ miss.card + t < miss.card := by omega
                simp only [g, dif_neg hnl]; omega
        refine ⟨g, hginj, hgdisj, ?_⟩
        rw [huni]; intro a ha b hb x hax hxb; exact ⟨ha.1.trans hax, hxb.trans hb.2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨fun i => (i.1 : ℤ), fun i j h => Fin.ext (Int.ofNat.inj h),
          fun i => by simp [hne], ?_⟩
        rw [hne]; intro a ha b hb x hax hxb
        simp only [Finset.coe_empty, Set.empty_union, Set.mem_range] at ha hb ⊢
        rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, rfl⟩
        have hxj : x.toNat ≤ j.1 := Int.toNat_le.2 hxb
        exact ⟨⟨x.toNat, lt_of_le_of_lt hxj j.2⟩, Int.toNat_of_nonneg (by omega)⟩
    let g : ∀ v : V, Fin (p v) → ℤ := fun v => Classical.choose (hfill v)
    have hg : ∀ v : V, Function.Injective (g v) ∧ (∀ i, g v i ∉ incidentColorFinset G f v) ∧
        IsIntInterval ((incidentColorFinset G f v : Set ℤ) ∪ Set.range (g v)) :=
      fun v => Classical.choose_spec (hfill v)
    let F : Sym2 (V ⊕ (Σ v : V, Fin (p v))) → ℤ := Sym2.lift ⟨fun x y =>
        match x, y with
        | Sum.inl u, Sum.inl v => f s(u, v)
        | Sum.inl _, Sum.inr w => g w.1 w.2
        | Sum.inr w, Sum.inl _ => g w.1 w.2
        | Sum.inr _, Sum.inr _ => 0,
        fun x y => by
          cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
    refine ⟨F, ?_, ?_⟩
    · rw [h_02]; intro x y₁ y₂ h₁ h₂ hne; cases x with
      | inl v =>
        cases y₁ with
        | inl u₁ =>
          cases y₂ with
          | inl u₂ =>
            exact (h_02 G f).1 hf v u₁ u₂ h₁ h₂ (fun h => hne (h ▸ rfl))
          | inr w₂ =>
            rcases w₂ with ⟨v₂, i₂⟩; dsimp [addPendants] at h₂; subst h₂
            intro heq; exact (hg v).2.1 i₂ ((h_40 G f v _).2 ⟨u₁, h₁, heq⟩)
        | inr w₁ =>
          rcases w₁ with ⟨v₁, i₁⟩; dsimp [addPendants] at h₁; subst h₁; cases y₂ with
          | inl u₂ =>
            intro heq; exact (hg v).2.1 i₁ ((h_40 G f v _).2 ⟨u₂, h₂, heq.symm⟩)
          | inr w₂ =>
            rcases w₂ with ⟨v₂, i₂⟩; dsimp [addPendants] at h₂; subst h₂
            intro heq; exact hne (congrArg
              (fun j : Fin (p v) => (Sum.inr ⟨v, j⟩ : V ⊕ Σ u : V, Fin (p u))) ((hg v).1 heq))
      | inr w =>
        cases y₁ <;> cases y₂ <;> simp only [addPendants] at h₁ h₂
        exact (hne (by rw [h₁, h₂])).elim
    · intro x; cases x with
      | inl v =>
        have hset : incidentColors (addPendants G p) F (Sum.inl v) =
            (incidentColorFinset G f v : Set ℤ) ∪ Set.range (g v) := by
          ext c
          simp only [incidentColors, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe,
            h_40, Set.mem_range]
          constructor
          · rintro ⟨w, hw, rfl⟩
            cases w with
            | inl u => exact Or.inl ⟨u, hw, rfl⟩
            | inr q =>
              rcases q with ⟨v', i⟩; dsimp [addPendants] at hw; subst hw; exact Or.inr ⟨i, rfl⟩
          · rintro (⟨u, hu, rfl⟩ | ⟨i, rfl⟩)
            · exact ⟨Sum.inl u, hu, rfl⟩
            · exact ⟨Sum.inr ⟨v, i⟩, rfl, rfl⟩
        rw [hset]; exact (hg v).2.2
      | inr w =>
        intro a ha b hb c hac hcb; rcases ha with ⟨y₁, hy₁, rfl⟩; rcases hb with ⟨y₂, hy₂, rfl⟩
        rcases y₁ with y₁ | y₁ <;> rcases y₂ with y₂ | y₂ <;> simp only [addPendants] at hy₁ hy₂
        rcases hy₁ with rfl; rcases hy₂ with rfl
        have hc : c = F s(Sum.inr w, Sum.inl w.1) := by omega
        exact hc ▸ ⟨Sum.inl w.1, rfl, rfl⟩
private lemma h_25 {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (M : ℕ) (f : Sym2 V → ℤ), IsProperEdgeColoring G f ∧
      ∀ e : Sym2 V, 0 ≤ f e ∧ f e < (M : ℤ) := by
  classical
  cases nonempty_fintype V
  let eS : Sym2 V ≃ Fin (Fintype.card (Sym2 V)) := Fintype.equivFin (Sym2 V)
  refine ⟨Fintype.card (Sym2 V), fun e => ((eS e).1 : ℤ), ?_,
    fun e => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (eS e).2⟩⟩
  intro e₁ e₂ _ _ hne _ _ _ heq
  exact hne (eS.injective (Fin.ext (Int.ofNat.inj heq)))
private lemma h_30 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) = k}.Nonempty := by
  rcases h_25 G with ⟨_, f, hf, _⟩
  exact ⟨_, f, hf, rfl⟩
private lemma h_35 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ k}.Nonempty := by
  rcases h_25 G with ⟨M, f, hf, hM⟩
  refine ⟨M, f, hf, fun v => ?_⟩
  refine (h_45 (lo := 0) (hi := (M : ℤ) - 1) ?_ (by omega)).trans
    (by omega)
  intro c hc
  rcases (h_40 G f v c).1 hc with ⟨u, _, rfl⟩
  exact ⟨(hM _).1, by have := (hM s(v, u)).2; omega⟩
private lemma h_53 {V : Type*} [Finite V] (G : SimpleGraph V) :
    {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) k}.Nonempty := by
  classical
  cases nonempty_fintype V
  rcases h_35 G with ⟨k, f, hf, hle⟩
  refine ⟨k, f, hf, fun v => ?_⟩
  have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
    ext c; exact h_40 G f v c
  exact hset ▸ h_13 _ (hle v)

/-- Exact equivalence between the pendant-edge definitions of `def(G)` and `def_loc(G)` (including
uniform addition of `k` pendant edges at every vertex) and minimum vertex missing-color counts
over all proper integer edge colorings of `G`. -/
theorem pendant_deficiency_characterizations {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    deficiency G = sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) = k} ∧
    localDef G = sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ k} ∧
    localDef G = sInf {k : ℕ | IsIntervalColorable (addPendants G (fun _ => k))} := by
  have h1 : deficiency G = sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) = k} := by
    let S₁ := {k : ℕ | ∃ p : V → ℕ, (∑ v : V, p v) = k ∧ IsIntervalColorable (addPendants G p)}
    let S₂ := {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) = k}
    have h21 : S₂ ⊆ S₁ := by
      rintro k ⟨f, hf, rfl⟩
      exact ⟨fun v => finsetLocalDef (incidentColorFinset G f v), rfl,
        (h_08 G _).2 ⟨f, hf, fun _ => le_rfl⟩⟩
    have hne₂ : S₂.Nonempty := h_30 G; have hne₁ : S₁.Nonempty := hne₂.mono h21
    refine le_antisymm (csInf_le_csInf (OrderBot.bddBelow S₁) hne₂ h21) ?_
    rcases Nat.sInf_mem hne₁ with ⟨p, hsum, hp⟩; rcases (h_08 G p).1 hp with ⟨f, hf, hle⟩
    have hmem : (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) ∈ S₂ := ⟨f, hf, rfl⟩
    exact (Nat.sInf_le hmem).trans ((Finset.sum_le_sum fun v _ => hle v).trans hsum.le)
  have h2 : {k : ℕ | ∃ p : V → ℕ, (∀ v : V, p v ≤ k) ∧ IsIntervalColorable (addPendants G p)} =
      {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
        ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ k} := by
    ext k; constructor
    · rintro ⟨p, hpk, hp⟩
      rcases (h_08 G p).1 hp with ⟨f, hf, hle⟩; exact ⟨f, hf, fun v => (hle v).trans (hpk v)⟩
    · rintro ⟨f, hf, hfk⟩
      exact ⟨fun _ => k, fun _ => le_rfl, (h_08 G _).2 ⟨f, hf, hfk⟩⟩
  have h3 : {k : ℕ | IsIntervalColorable (addPendants G (fun _ => k))} =
      {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
        ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ k} := by
    ext k; exact h_08 G (fun _ => k)
  exact ⟨h1, congrArg sInf h2, by rw [localDef, h2, h3]⟩
private lemma h_46 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : Sym2 V → ℤ} (hf : IsProperEdgeColoring G f) {k : ℕ}
    (hk : (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) ≤ k) :
    deficiency G ≤ k := by
  rw [(pendant_deficiency_characterizations G).1]
  have hmem : (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) ∈
      {m : ℕ | ∃ g : Sym2 V → ℤ, IsProperEdgeColoring G g ∧
        (∑ v : V, finsetLocalDef (incidentColorFinset G g v)) = m} := ⟨f, hf, rfl⟩
  exact (Nat.sInf_le hmem).trans hk
private lemma h_12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) = deficiency G := by
  rw [(pendant_deficiency_characterizations G).1]
  exact Nat.sInf_mem (h_30 G)
private lemma h_43 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : Sym2 V → ℤ} (hf : IsProperEdgeColoring G f) {k : ℕ}
    (hk : ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ k) :
    localDef G ≤ k := by
  rw [(pendant_deficiency_characterizations G).2.1]
  exact Nat.sInf_le ⟨f, hf, hk⟩
private lemma h_14 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ localDef G := by
  rw [(pendant_deficiency_characterizations G).2.1]
  exact Nat.sInf_mem (h_35 G)
private lemma h_44 {V : Type*} (G : SimpleGraph V)
    {f : Sym2 V → ℤ} (hf : IsProperEdgeColoring G f) {k : ℕ}
    (hk : ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) k) :
    weakLocalDef G ≤ k :=
  Nat.sInf_le ⟨f, hf, hk⟩
private lemma h_10 {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) (weakLocalDef G) :=
  Nat.sInf_mem (h_53 G)
private lemma iso_pull {X Y : Type*} [Fintype X] [Fintype Y]
    {G₁ : SimpleGraph X} {G₂ : SimpleGraph Y}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (φ : G₁ ≃g G₂)
    (f : Sym2 Y → ℤ) (hf : IsProperEdgeColoring G₂ f) :
    IsProperEdgeColoring G₁ (fun s => f (s.map φ)) ∧
    ∀ v : X, incidentColorFinset G₁ (fun s => f (s.map φ)) v = incidentColorFinset G₂ f (φ v) := by
  classical
  refine ⟨?_, fun v => ?_⟩
  · rw [h_02]
    intro v u₁ u₂ h₁ h₂ hne; exact (h_02 G₂ f).1 hf (φ v) (φ u₁) (φ u₂)
      (φ.map_rel_iff.2 h₁) (φ.map_rel_iff.2 h₂) (fun h => hne (φ.injective h))
  · ext c; rw [h_40, h_40]
    refine ⟨fun ⟨u, hu, hc⟩ => ⟨φ u, φ.map_rel_iff.2 hu, by simpa using hc⟩,
      fun ⟨w, hw, hc⟩ => ⟨φ.symm w, by simpa using (φ.symm.map_rel_iff.2 hw), by simpa using hc⟩⟩
open Finset in
private lemma iso_inv {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    deficiency G = deficiency H ∧ localDef G = localDef H ∧ weakLocalDef G = weakLocalDef H := by
  classical
  have pull := iso_pull e
  have pull_symm := iso_pull e.symm
  have hGH : deficiency G ≤ deficiency H ∧ localDef G ≤ localDef H ∧
      weakLocalDef G ≤ weakLocalDef H := by
    refine ⟨?_, ?_, ?_⟩
    · rcases h_12 H with ⟨f, hf, hsum⟩
      rcases pull f hf with ⟨hf', hset⟩; refine h_46 G hf' ?_; rw [← hsum]; refine le_of_eq ?_
      refine Finset.sum_bij (fun v _ => e v) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => e.injective h)
        (fun w _ => ⟨e.symm w, mem_univ _, e.apply_symm_apply w⟩)
        (fun v _ => congrArg finsetLocalDef (hset v))
    · rcases h_14 H with ⟨f, hf, hle⟩
      rcases pull f hf with ⟨hf', hset⟩; refine h_43 G hf' fun v => ?_
      rw [hset v]; exact hle (e v)
    · rcases h_10 H with ⟨f, hf, hle⟩
      rcases pull f hf with ⟨hf', hset⟩; refine h_44 G hf' fun v => ?_
      have heq : incidentColors G (fun s => f (s.map e)) v = incidentColors H f (e v) := by
        ext c; rw [← h_40, ← h_40, hset v]
      rw [heq]; exact hle (e v)
  have hHG : deficiency H ≤ deficiency G ∧ localDef H ≤ localDef G ∧
      weakLocalDef H ≤ weakLocalDef G := by
    refine ⟨?_, ?_, ?_⟩
    · rcases h_12 G with ⟨f, hf, hsum⟩
      rcases pull_symm f hf with ⟨hf', hset⟩; refine h_46 H hf' ?_; rw [← hsum]; refine le_of_eq ?_
      refine Finset.sum_bij (fun w _ => e.symm w) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => e.symm.injective h)
        (fun v _ => ⟨e v, mem_univ _, e.symm_apply_apply v⟩)
        (fun w _ => congrArg finsetLocalDef (hset w))
    · rcases h_14 G with ⟨f, hf, hle⟩
      rcases pull_symm f hf with ⟨hf', hset⟩; refine h_43 H hf' fun w => ?_
      rw [hset w]; exact hle (e.symm w)
    · rcases h_10 G with ⟨f, hf, hle⟩
      rcases pull_symm f hf with ⟨hf', hset⟩; refine h_44 H hf' fun w => ?_
      have heq : incidentColors H (fun s => f (s.map e.symm)) w =
          incidentColors G f (e.symm w) := by
        ext c; rw [← h_40, ← h_40, hset w]
      rw [heq]; exact hle (e.symm w)
  exact ⟨le_antisymm hGH.1 hHG.1, le_antisymm hGH.2.1 hHG.2.1, le_antisymm hGH.2.2 hHG.2.2⟩

/-- The fundamental inequality `def_wloc(G) <= def_loc(G) <= def(G)` and simultaneous zero
characterization `def_wloc(G) = 0 <-> def_loc(G) = 0 <-> def(G) = 0 <-> IsIntervalColorable G`
for every finite simple graph `G`. -/
theorem deficiency_hierarchy_and_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    weakLocalDef G ≤ localDef G ∧ localDef G ≤ deficiency G ∧
    (weakLocalDef G = 0 ↔ IsIntervalColorable G) ∧
    (localDef G = 0 ↔ IsIntervalColorable G) ∧
    (deficiency G = 0 ↔ IsIntervalColorable G) := by
  classical
  have hwl : weakLocalDef G ≤ localDef G := by
    rcases h_14 G with ⟨f, hf, hle⟩; refine h_44 G hf fun v => ?_
    have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
      ext c; exact h_40 G f v c
    exact hset ▸ h_13 _ (hle v)
  have hld : localDef G ≤ deficiency G := by
    rcases h_12 G with ⟨f, hf, hsum⟩; refine h_43 G hf fun v => ?_
    rw [← hsum]
    exact Finset.single_le_sum (f := fun u => finsetLocalDef (incidentColorFinset G f u))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hdz : deficiency G = 0 ↔ IsIntervalColorable G := by
    constructor
    · intro h0; rcases h_12 G with ⟨f, hf, hsum⟩
      rw [h0, Finset.sum_eq_zero_iff] at hsum; refine ⟨f, hf, fun v => ?_⟩
      have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
        ext c; exact h_40 G f v c
      exact hset ▸ (h_20 _).1 (hsum v (Finset.mem_univ v))
    · rintro ⟨f, hf, hint⟩
      refine Nat.eq_zero_of_le_zero (h_46 G hf ?_)
      refine le_of_eq (Finset.sum_eq_zero fun v _ => (h_20 _).2 ?_)
      have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
        ext c; exact h_40 G f v c
      exact hset.symm ▸ hint v
  have hwz : weakLocalDef G = 0 ↔ IsIntervalColorable G := by
    constructor
    · intro h0
      rcases h_10 G with ⟨f, hf, hw⟩; rw [h0] at hw; exact ⟨f, hf, fun v => (h_50 _).1 (hw v)⟩
    · intro hint; have hd0 : deficiency G = 0 := hdz.2 hint; omega
  have hlz : localDef G = 0 ↔ IsIntervalColorable G :=
    ⟨fun h0 => hwz.1 (by omega), fun hint => by have := hdz.2 hint; omega⟩
  exact ⟨hwl, hld, hwz, hlz, hdz⟩

/-- Exact behavior of all three deficiency invariants under disjoint union of finite simple graphs:
`def` is additive while `def_loc` and `def_wloc` take the maximum. -/
theorem disjointUnion_deficiency_triple {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    deficiency (graphDisjointUnion G₁ G₂) = deficiency G₁ + deficiency G₂ ∧
    localDef (graphDisjointUnion G₁ G₂) = max (localDef G₁) (localDef G₂) ∧
    weakLocalDef (graphDisjointUnion G₁ G₂) = max (weakLocalDef G₁) (weakLocalDef G₂) := by
  classical
  let U := graphDisjointUnion G₁ G₂
  have combine : ∀ (f₁ : Sym2 V₁ → ℤ) (f₂ : Sym2 V₂ → ℤ),
      IsProperEdgeColoring G₁ f₁ → IsProperEdgeColoring G₂ f₂ →
      ∃ f : Sym2 (V₁ ⊕ V₂) → ℤ, IsProperEdgeColoring U f ∧
        (∀ v : V₁, incidentColorFinset U f (Sum.inl v) = incidentColorFinset G₁ f₁ v) ∧
        (∀ v : V₂, incidentColorFinset U f (Sum.inr v) = incidentColorFinset G₂ f₂ v) := by
    intro f₁ f₂ hf₁ hf₂; let f : Sym2 (V₁ ⊕ V₂) → ℤ := Sym2.lift ⟨fun x y =>
      match x, y with
      | Sum.inl u, Sum.inl v => f₁ s(u, v)
      | Sum.inr u, Sum.inr v => f₂ s(u, v)
      | _, _ => 0,
      fun x y => by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩
    refine ⟨f, ?_, fun v => ?_, fun v => ?_⟩
    · rw [h_02]; intro x y₁ y₂ h₁ h₂ hne; cases x <;> cases y₁ <;> cases y₂
      · exact (h_02 G₁ f₁).1 hf₁ _ _ _ h₁ h₂ (fun h => hne (h ▸ rfl))
      · exact h₂.elim
      · exact h₁.elim
      · exact h₁.elim
      · exact h₁.elim
      · exact h₁.elim
      · exact h₂.elim
      · exact (h_02 G₂ f₂).1 hf₂ _ _ _ h₁ h₂ (fun h => hne (h ▸ rfl))
    · ext c; simp only [h_40, incidentColors, Set.mem_ofPred_eq]; constructor
      · rintro ⟨w, hw, rfl⟩
        cases w with
        | inl u => exact ⟨u, hw, rfl⟩
        | inr _ => exact False.elim hw
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Sum.inl u, hu, rfl⟩
    · ext c; simp only [h_40, incidentColors, Set.mem_ofPred_eq]; constructor
      · rintro ⟨w, hw, rfl⟩
        cases w with
        | inl _ => exact False.elim hw
        | inr u => exact ⟨u, hw, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨Sum.inr u, hu, rfl⟩
  have restrict : ∀ (f : Sym2 (V₁ ⊕ V₂) → ℤ), IsProperEdgeColoring U f →
      IsProperEdgeColoring G₁ (fun e => f (e.map Sum.inl)) ∧
      IsProperEdgeColoring G₂ (fun e => f (e.map Sum.inr)) ∧
      (∀ v : V₁, incidentColorFinset G₁ (fun e => f (e.map Sum.inl)) v =
        incidentColorFinset U f (Sum.inl v)) ∧
      (∀ v : V₂, incidentColorFinset G₂ (fun e => f (e.map Sum.inr)) v =
        incidentColorFinset U f (Sum.inr v)) := by
    intro f hf; refine ⟨?_, ?_, fun v => ?_, fun v => ?_⟩
    · rw [h_02]; intro v u₁ u₂ h₁ h₂ hne
      exact (h_02 U f).1 hf (Sum.inl v) (Sum.inl u₁) (Sum.inl u₂) h₁ h₂
        (fun h => hne (Sum.inl.inj h))
    · rw [h_02]; intro v u₁ u₂ h₁ h₂ hne
      exact (h_02 U f).1 hf (Sum.inr v) (Sum.inr u₁) (Sum.inr u₂) h₁ h₂
        (fun h => hne (Sum.inr.inj h))
    · ext c; simp only [h_40, incidentColors, Set.mem_ofPred_eq]
      refine ⟨fun ⟨u, hu, h⟩ => ⟨Sum.inl u, hu, h⟩, fun ⟨w, hw, h⟩ => ?_⟩
      cases w with
      | inl u => exact ⟨u, hw, h⟩
      | inr _ => exact False.elim hw
    · ext c; simp only [h_40, incidentColors, Set.mem_ofPred_eq]
      refine ⟨fun ⟨u, hu, h⟩ => ⟨Sum.inr u, hu, h⟩, fun ⟨w, hw, h⟩ => ?_⟩
      cases w with
      | inl _ => exact False.elim hw
      | inr u => exact ⟨u, hw, h⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rcases h_12 G₁ with ⟨f₁, hf₁, hs₁⟩; rcases h_12 G₂ with ⟨f₂, hf₂, hs₂⟩
    rcases combine f₁ f₂ hf₁ hf₂ with ⟨f, hf, h₁, h₂⟩; refine h_46 U hf ?_
    rw [Fintype.sum_sum_type]
    simp_rw [h₁, h₂, hs₁, hs₂]
    exact le_rfl
  · rcases h_12 U with ⟨f, hf, hs⟩
    rcases restrict f hf with ⟨hf₁, hf₂, h₁, h₂⟩; have hd₁ := h_46 G₁ hf₁ le_rfl
    have hd₂ := h_46 G₂ hf₂ le_rfl; rw [← hs, Fintype.sum_sum_type]
    simp_rw [← h₁, ← h₂]
    exact Nat.add_le_add hd₁ hd₂
  · rcases h_14 G₁ with ⟨f₁, hf₁, hl₁⟩
    rcases h_14 G₂ with ⟨f₂, hf₂, hl₂⟩; rcases combine f₁ f₂ hf₁ hf₂ with ⟨f, hf, h₁, h₂⟩
    refine h_43 U hf fun x => ?_
    cases x with
    | inl v => rw [h₁ v]; exact (hl₁ v).trans (le_max_left _ _)
    | inr v => rw [h₂ v]; exact (hl₂ v).trans (le_max_right _ _)
  · rcases h_14 U with ⟨f, hf, hl⟩; rcases restrict f hf with ⟨hf₁, hf₂, h₁, h₂⟩
    exact max_le (h_43 G₁ hf₁ fun v => (h₁ v).symm ▸ hl (Sum.inl v))
      (h_43 G₂ hf₂ fun v => (h₂ v).symm ▸ hl (Sum.inr v))
  · rcases h_10 G₁ with ⟨f₁, hf₁, hw₁⟩
    rcases h_10 G₂ with ⟨f₂, hf₂, hw₂⟩; rcases combine f₁ f₂ hf₁ hf₂ with ⟨f, hf, h₁, h₂⟩
    refine h_44 U hf fun x => ?_
    cases x with
    | inl v =>
      have heq : incidentColors U f (Sum.inl v) = incidentColors G₁ f₁ v := by
        ext c; rw [← h_40, ← h_40, h₁ v]
      rw [heq]; exact h_33 (hw₁ v) (le_max_left _ _)
    | inr v =>
      have heq : incidentColors U f (Sum.inr v) = incidentColors G₂ f₂ v := by
        ext c; rw [← h_40, ← h_40, h₂ v]
      rw [heq]; exact h_33 (hw₂ v) (le_max_right _ _)
  · rcases h_10 U with ⟨f, hf, hw⟩; rcases restrict f hf with ⟨hf₁, hf₂, h₁, h₂⟩
    refine max_le (h_44 G₁ hf₁ fun v => ?_)
      (h_44 G₂ hf₂ fun v => ?_)
    · have heq : incidentColors G₁ (fun e => f (e.map Sum.inl)) v =
          incidentColors U f (Sum.inl v) := by
        ext c; rw [← h_40, ← h_40, h₁ v]
      exact heq.symm ▸ hw (Sum.inl v)
    · have heq : incidentColors G₂ (fun e => f (e.map Sum.inr)) v =
          incidentColors U f (Sum.inr v) := by
        ext c; rw [← h_40, ← h_40, h₂ v]
      exact heq.symm ▸ hw (Sum.inr v)

private def h_01 {V : Type*} (G : SimpleGraph V) (q : ℕ)
    (c : Sym2 V → Fin q) : Prop :=
  ∀ (v u₁ u₂ : V), G.Adj v u₁ → G.Adj v u₂ → u₁ ≠ u₂ → c s(v, u₁) ≠ c s(v, u₂)
private lemma h_22 {V : Type*} [Finite V] (G : SimpleGraph V)
    {q : ℕ} {c : Sym2 V → Fin q} (hc : h_01 G q c) :
    localDef G ≤ q - 2 := by
  classical
  cases nonempty_fintype V
  let f : Sym2 V → ℤ := fun e => ((c e).1 : ℤ)
  have hf : IsProperEdgeColoring G f := by
    rw [h_02]; intro v u₁ u₂ h₁ h₂ hne heq; exact hc v u₁ u₂ h₁ h₂ hne (Fin.ext (Int.ofNat.inj heq))
  refine h_43 G hf fun v => ?_
  set A := incidentColorFinset G f v
  by_cases hA : A.card ≤ 1
  · by_cases hne : A.Nonempty
    · have h1 : A.card = 1 := by
        have := Finset.card_pos.2 hne; omega
      rcases Finset.card_eq_one.1 h1 with ⟨z, hz⟩
      simp [finsetLocalDef, hz]
    · simp [finsetLocalDef, hne]
  · have hq : 1 ≤ q := by
      have hne : A.Nonempty := Finset.card_pos.1 (by omega)
      rcases (h_40 G f v _).1 (hne.choose_spec) with ⟨u, _, _⟩
      exact Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ c s(v, u)))
    have hle := h_45 (A := A) (lo := 0) (hi := (q : ℤ) - 1)
      (fun x hx => by
        rcases (h_40 G f v x).1 hx with ⟨u, _, rfl⟩
        exact ⟨Int.natCast_nonneg _, by have := (c s(v, u)).2; dsimp [f]; omega⟩)
      (by omega)
    omega
private def h_00 {V : Type*} (H : SimpleGraph V) {q : ℕ} (c : Sym2 V → Fin q)
    (α β : Fin q) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (c s(u, v) = α ∨ c s(u, v) = β)
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h => H.ne_of_adj h.1 rfl⟩
private noncomputable def h_47 {V : Type*} (H : SimpleGraph V) {q : ℕ}
    (c : Sym2 V → Fin q) (α β : Fin q) (x : V) : Sym2 V → Fin q := by
  classical
  exact Sym2.lift ⟨fun u v =>
    if H.Adj u v ∧ (h_00 H c α β).Reachable x u then
      if c s(u, v) = α then β else if c s(u, v) = β then α else c s(u, v)
    else c s(u, v),
    fun u v => by
      simp only [Sym2.eq_swap]; by_cases hadj : H.Adj u v
      · have hsym : H.Adj v u := (hadj).symm; by_cases hcol : c s(v, u) = α ∨ c s(v, u) = β
        · have hedge : (h_00 H c α β).Adj u v :=
            ⟨hadj, by simpa only [Sym2.eq_swap] using hcol⟩
          have hriff : (h_00 H c α β).Reachable x u ↔
              (h_00 H c α β).Reachable x v :=
            ⟨fun h => h.trans hedge.reachable, fun h => h.trans hedge.symm.reachable⟩
          by_cases hru : (h_00 H c α β).Reachable x u
          · have hrv : (h_00 H c α β).Reachable x v := hriff.1 hru
            simp [hadj, hsym, hru, hrv]
          · have hrv : ¬ (h_00 H c α β).Reachable x v := fun h => hru (hriff.2 h)
            simp [hadj, hsym, hru, hrv]
        · rcases not_or.1 hcol with ⟨h₁, h₂⟩
          split_ifs <;> simp_all [Sym2.eq_swap]
      · have hsym : ¬ H.Adj v u := fun h => hadj h.symm
        simp [hadj, hsym]⟩
private lemma h_15 {V : Type*} (H : SimpleGraph V) {q : ℕ}
    (c : Sym2 V → Fin q) (α β : Fin q) (x u v : V)
    [Decidable (H.Adj u v ∧ (h_00 H c α β).Reachable x u)] :
    h_47 H c α β x s(u, v) = if H.Adj u v ∧ (h_00 H c α β).Reachable x u then
        if c s(u, v) = α then β else if c s(u, v) = β then α else c s(u, v)
      else c s(u, v) := by
  dsimp [h_47]; split_ifs <;> simp_all
private lemma h_29 {V : Type*} {H : SimpleGraph V} {q : ℕ}
    {c : Sym2 V → Fin q} (hc : h_01 H q c) (α β : Fin q) (x : V) :
    h_01 H q (h_47 H c α β x) := by
  classical
  intro v u₁ u₂ h₁ h₂ hne
  have hold := hc v u₁ u₂ h₁ h₂ hne
  rw [h_15 H c α β x v u₁, h_15 H c α β x v u₂]
  by_cases hr : (h_00 H c α β).Reachable x v
  · simp only [h₁, h₂, hr, and_self, ↓reduceIte]
    split_ifs <;> intro heq <;> simp_all
  · simp only [hr, and_false, ↓reduceIte]; exact hold
private def h_41 {V : Type*} (H : SimpleGraph V) {q : ℕ} (c : Sym2 V → Fin q)
    (v : V) (α : Fin q) : Prop :=
  ∀ u : V, H.Adj v u → c s(v, u) ≠ α
private lemma h_26 {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {q : ℕ} (c : Sym2 V → Fin q) (_hc : h_01 H q c) (v : V) (hv : H.degree v < q) :
    ∃ α : Fin q, h_41 H c v α := by
  classical
  let used : Finset (Fin q) := (H.neighborFinset v).image (fun u => c s(v, u))
  have hlt : used.card < (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_image_le (by rwa [SimpleGraph.card_neighborFinset_eq_degree])
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨α, _, hα⟩
  refine ⟨α, fun u hu heq => hα ?_⟩
  exact Finset.mem_image.2 ⟨u, (SimpleGraph.mem_neighborFinset ..).2 hu, heq⟩
private lemma h_17 {V : Type*} {H : SimpleGraph V} {q : ℕ}
    {c : Sym2 V → Fin q} (_hc : h_01 H q c) {α β : Fin q} (hαβ : α ≠ β)
    {x : V} (hβ : h_41 H c x β) :
    h_41 H (h_47 H c α β x) x α := by
  classical
  intro u hu
  rw [h_15]
  have hr : (h_00 H c α β).Reachable x x := SimpleGraph.Reachable.refl x
  simp only [hu, hr, and_self, ↓reduceIte]
  by_cases h1 : c s(x, u) = α
  · simp [h1, hαβ.symm]
  · have h2 : c s(x, u) ≠ β := hβ u hu
    simp [h1, h2]
private lemma h_03 {V : Type*} {H : SimpleGraph V}
    {q : ℕ} (c : Sym2 V → Fin q) (α β : Fin q) {x y : V}
    (hnr : ¬ (h_00 H c α β).Reachable x y) {γ : Fin q}
    (hγ : h_41 H c y γ) :
    h_41 H (h_47 H c α β x) y γ := by
  classical
  intro u hu
  rw [h_15, if_neg (fun h => hnr h.2)]; exact hγ u hu
private lemma h_06 {V : Type*} {H : SimpleGraph V}
    {q : ℕ} (c : Sym2 V → Fin q) (α β : Fin q) (x y : V) {γ : Fin q}
    (hγα : γ ≠ α) (hγβ : γ ≠ β) (hγ : h_41 H c y γ) :
    h_41 H (h_47 H c α β x) y γ := by
  classical
  intro u hu
  rw [h_15]; split_ifs <;> simp [hγα.symm, hγβ.symm, hγ u hu]
open SimpleGraph in
private lemma h_49 {V : Type*} {H : SimpleGraph V} {q : ℕ}
    {c : Sym2 V → Fin q} (hc : h_01 H q c) :
    ∀ {α β : Fin q} {x y : V} (p : (h_00 H c α β).Walk x y), p.IsPath →
      ∀ (prev : Option V), (∀ w : V, prev ≠ some w → H.Adj x w → c s(x, w) ≠ β) →
      (∀ w ∈ prev, w ∉ p.support.tail) → 0 < p.length →
      if p.length % 2 = 1 then ¬ h_41 H c y α else ¬ h_41 H c y β
  | _, _, _, _, .nil, _, _, _, _, hpos => (Nat.lt_irrefl 0 hpos).elim
  | α, β, x, y, @SimpleGraph.Walk.cons _ _ _ z _ hxz rest, hpath, prev, hnoβ, hprev, _ => by
    have hzx_ne : ∀ w, prev = some w → z ≠ w := by
      intro w hw hzw; subst hzw; apply hprev z hw
      rw [Walk.support_cons, List.tail_cons]; exact rest.start_mem_support
    have hxα : c s(x, z) = α := hxz.2.resolve_right (hnoβ z (fun hw => hzx_ne _ hw rfl) hxz.1)
    have hzxα : c s(z, x) = α := by simpa only [Sym2.eq_swap] using hxα
    cases rest with
    | nil =>
      simp only [Walk.length_cons, Walk.length_nil, ↓reduceIte]
      exact fun hf => hf x hxz.1.symm hzxα
    | @cons z t y hzt tail =>
      let hsub : (h_00 H c β α).Walk z y := (Walk.cons hzt tail).map
          (⟨id, fun h => ⟨h.1, h.2.symm⟩⟩ :
            h_00 H c α β →g h_00 H c β α)
      have hsub_sup : hsub.support = (Walk.cons hzt tail).support := by
        dsimp only [hsub]; rw [Walk.support_map]; exact List.map_id _
      have hsub_path : hsub.IsPath := Walk.IsPath.mk' (by
        rw [hsub_sup]; exact hpath.of_cons.support_nodup)
      have hnoα : ∀ w : V, some x ≠ some w → H.Adj z w → c s(z, w) ≠ α := by
        intro w hne hw heq
        exact hc z w x hw hxz.1.symm (fun h => hne (h ▸ rfl)) (heq.trans hzxα.symm)
      have hx_notin : ∀ w ∈ (some x : Option V), w ∉ hsub.support.tail := by
        intro w hw hm; simp only [Option.mem_def, Option.some.injEq] at hw
        subst hw; have hxn : x ∉ (Walk.cons hzt tail).support :=
          ((Walk.cons_isPath_iff hxz _).1 hpath).2
        have hm' : x ∈ (Walk.cons hzt tail).support.tail := by
          rwa [hsub_sup] at hm
        exact hxn (List.mem_of_mem_tail hm')
      have hlen : hsub.length = tail.length + 1 := by simp [hsub]
      have hih := h_49 hc hsub hsub_path (some x) hnoα hx_notin (by omega); rw [hlen] at hih
      have hlen2 : (Walk.cons hxz (Walk.cons hzt tail)).length =
          tail.length + 2 := rfl
      by_cases hmod : (tail.length + 1) % 2 = 1
      · have hmod2 : (tail.length + 2) % 2 ≠ 1 := by omega
        rw [if_pos hmod] at hih; rwa [if_neg (hlen2 ▸ hmod2)]
      · have hmod2 : (tail.length + 2) % 2 = 1 := by omega
        rw [if_neg hmod] at hih; rwa [if_pos (hlen2 ▸ hmod2)]
termination_by _ _ _ _ p => p.length
decreasing_by
  subst_vars; simp only [Walk.length_map, Walk.length_cons]; omega
private lemma h_74 {V : Type*} {H : SimpleGraph V} {q : ℕ}
    {c : Sym2 V → Fin q} (hc : h_01 H q c) {α β : Fin q}
    {x y : V} (hxy : x ≠ y) (hxβ : h_41 H c x β)
    (hyα : h_41 H c y α) (hyβ : h_41 H c y β) :
    ¬ (h_00 H c α β).Reachable x y := by
  intro hr
  rcases hr.exists_isPath with ⟨p, hp⟩
  have hpos : 0 < p.length := by cases p with | nil => exact (hxy rfl).elim | cons => simp
  have h := h_49 hc p hp none (fun w _ => hxβ w) (by simp) hpos
  split_ifs at h
  · exact h hyα
  · exact h hyβ
private lemma h_36 {V : Type*} {H : SimpleGraph V} {q : ℕ}
    {c : Sym2 V → Fin q} (hc : h_01 H q c) {α β : Fin q}
    (side : V → Bool) (hbip : ∀ ⦃u v⦄, H.Adj u v → side u ≠ side v)
    {x y : V} (hside : side x ≠ side y) (hxβ : h_41 H c x β)
    (hyα : h_41 H c y α) :
    ¬ (h_00 H c α β).Reachable x y := by
  intro hr
  rcases hr.exists_isPath with ⟨p, hp⟩
  have hparity : ∀ {a b : V} (w : (h_00 H c α β).Walk a b),
      (w.length % 2 = 1 ↔ side a ≠ side b) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a m b ham rest ih =>
      have h1 : side a ≠ side m := hbip ham.1; simp only [SimpleGraph.Walk.length_cons]
      by_cases h2 : rest.length % 2 = 1
      · have hmb : side m ≠ side b := ih.1 h2; have hab : side a = side b := by
          revert h1 hmb; cases side a <;> cases side m <;> cases side b <;> simp
        exact ⟨fun h => by omega, fun h => (h hab).elim⟩
      · have hmb : side m = side b := not_ne_iff.1 (fun h => h2 (ih.2 h))
        exact ⟨fun _ => hmb ▸ h1, fun _ => by omega⟩
  have hodd : p.length % 2 = 1 := (hparity p).2 hside
  have hpos : 0 < p.length := by omega
  have h := h_49 hc p hp none (fun w _ => hxβ w) (by simp) hpos
  rw [if_pos hodd] at h
  exact h hyα
private lemma h_65 {V : Type*} [DecidableEq V] {H : SimpleGraph V} {q : ℕ}
    {c : Sym2 V → Fin q} (hc : h_01 H q c) {x y : V} (hxy : x ≠ y)
    (hnadj : ¬ H.Adj x y) {α : Fin q} (hx : h_41 H c x α) (hy : h_41 H c y α) :
    h_01 (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) q
      (fun e => if e = s(x, y) then α else c e) := by
  have hadj : ∀ a b : V, (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj a b ↔
      H.Adj a b ∨ s(a, b) = s(x, y) := by
    intro a b; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    exact ⟨fun h => h.imp_right And.left, fun h => h.imp_right fun heq =>
      ⟨heq, fun hab => by
          subst hab; rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy rfl⟩⟩
  intro v u₁ u₂ h₁ h₂ hne
  rw [hadj] at h₁ h₂
  by_cases g₁ : s(v, u₁) = s(x, y) <;> by_cases g₂ : s(v, u₂) = s(x, y)
  · exfalso; refine hne ?_
    have : s(v, u₁) = s(v, u₂) := g₁.trans g₂.symm
    rcases Sym2.eq_iff.1 this with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rcases h₁ with h | h
      · exact (H.ne_of_adj h rfl).elim
      · exact (hxy (by rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)).elim
  · simp only [g₁, g₂, ↓reduceIte]; have h₂' : H.Adj v u₂ := h₂.resolve_right g₂
    rcases Sym2.eq_iff.1 g₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hx u₂ h₂' h.symm
    · exact fun h => hy u₂ h₂' h.symm
  · simp only [g₁, g₂, ↓reduceIte]; have h₁' : H.Adj v u₁ := h₁.resolve_right g₁
    rcases Sym2.eq_iff.1 g₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx u₁ h₁'
    · exact hy u₁ h₁'
  · simp only [g₁, g₂, ↓reduceIte]
    exact hc v u₁ u₂ (h₁.resolve_right g₁) (h₂.resolve_right g₂) hne
open SimpleGraph in
private lemma h_66 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbip : G.IsBipartite) (h0 : 0 < G.maxDegree) :
    ∃ c : Sym2 V → Fin G.maxDegree, h_01 G G.maxDegree c := by
  classical
  rcases hbip with ⟨col⟩
  let side : V → Bool := fun v => col v == 1
  have hside : ∀ ⦃u v : V⦄, G.Adj u v → side u ≠ side v := by
    intro u v huv; have hne : col u ≠ col v := col.valid huv
    have hcu := (col u).2; have hcv := (col v).2; simp only [side]
    by_cases h1 : (col u).1 = 1 <;> by_cases h2 : (col v).1 = 1
    · exact (hne (Fin.ext (h1.trans h2.symm))).elim
    · have eu : col u = 1 := Fin.ext h1; have ev : col v ≠ 1 := fun h => h2 (congrArg Fin.val h)
      simp [eu, ev]
    · have eu : col u ≠ 1 := fun h => h1 (congrArg Fin.val h)
      have ev : col v = 1 := Fin.ext h2
      simp [eu, ev]
    · exact (hne (Fin.ext (by omega))).elim
  set Δ := G.maxDegree
  have hind : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      H.edgeFinset.card = m → ∃ c : Sym2 V → Fin Δ, h_01 H Δ c := by
    intro m
    induction m with
    | zero =>
      intro H _ _ hm; have hemp : H.edgeFinset = ∅ := Finset.card_eq_zero.1 hm
      refine ⟨fun _ => ⟨0, h0⟩, fun v u₁ _ h₁ => ?_⟩
      · exact False.elim (by
          have : s(v, u₁) ∈ H.edgeFinset := mem_edgeFinset.2 h₁
          simp [hemp] at this)
    | succ k ih =>
      intro H _ hHG hm; have hne : H.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
      rcases hne with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_adj : H.Adj x y := mem_edgeFinset.1 he
        have hxy : x ≠ y := H.ne_of_adj hxy_adj; let H' : SimpleGraph V := H.deleteEdges {s(x, y)}
        have hH'G : H' ≤ G := (H.deleteEdges_le _).trans hHG
        have hcard : H'.edgeFinset.card = k := by
          have : H'.edgeFinset = H.edgeFinset.erase s(x, y) := by
            ext f; simp [H', mem_edgeFinset, Set.mem_singleton_iff, and_comm]
          rw [this, Finset.card_erase_of_mem he, hm]; omega
        rcases ih H' hH'G hcard with ⟨c, hc⟩
        have hlt_end : ∀ {u v : V}, H.Adj u v → s(u, v) = s(x, y) → H'.degree u < Δ := by
          intro u v huv heq; have hss : H'.neighborFinset u ⊂ H.neighborFinset u :=
            Finset.ssubset_iff_subset_ne.2 ⟨fun w hw =>
              (H.mem_neighborFinset u w).2
                ((H.deleteEdges_le _) ((H'.mem_neighborFinset u w).1 hw)),
              fun h => (H.deleteEdges_adj.1
                ((H'.mem_neighborFinset u v).1 (h ▸ (H.mem_neighborFinset u v).2 huv))).2
                (Set.mem_singleton_iff.2 heq)⟩
          exact lt_of_lt_of_le (Finset.card_lt_card hss)
            ((SimpleGraph.degree_le_of_le hHG).trans (G.degree_le_maxDegree u))
        have hxlt : H'.degree x < Δ := hlt_end hxy_adj rfl
        have hylt : H'.degree y < Δ := hlt_end hxy_adj.symm Sym2.eq_swap
        rcases h_26 H' c hc x hxlt with ⟨β, hxβ⟩; rcases h_26 H' c hc y hylt with ⟨α, hyα⟩
        have hsup : H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H := by
          ext u v
          simp only [H', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            SimpleGraph.fromEdgeSet_adj]
          constructor
          · rintro (⟨h, _⟩ | ⟨heq, _⟩)
            · exact h
            · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxy_adj
              · exact (hxy_adj).symm
          · intro huv; by_cases heq : s(u, v) = s(x, y)
            · exact Or.inr ⟨heq, H.ne_of_adj huv⟩
            · exact Or.inl ⟨huv, heq⟩
        have hnadj : ¬ H'.Adj x y := fun h =>
          (H.deleteEdges_adj.1 h).2 (Set.mem_singleton _)
        by_cases hαβ : α = β
        · subst hαβ; exact ⟨_, hsup ▸ h_65 hc hxy hnadj hxβ hyα⟩
        · have hnr : ¬ (h_00 H' c α β).Reachable x y :=
            h_36 hc side
              (fun _ _ h => hside (hH'G h)) (hside (hHG hxy_adj)) hxβ hyα
          let c' := h_47 H' c α β x; have hc' : h_01 H' Δ c' := h_29 hc α β x
          have hxα' : h_41 H' c' x α := h_17 hc hαβ hxβ
          have hyα' : h_41 H' c' y α := h_03 c α β hnr hyα
          exact ⟨_, hsup ▸ h_65 hc' hxy hnadj hxα' hyα'⟩
  exact hind G.edgeFinset.card G le_rfl rfl
private lemma h_51 {V : Type*} {x : V} :
    ∀ (m : ℕ) (H : SimpleGraph V) {q : ℕ} (c : Sym2 V → Fin q) (fan : List V) (y : V)
      (α : Fin q), fan.length = m → h_01 H q c → fan.Nodup → y ∉ fan →
      y ≠ x → ¬ H.Adj x y → (∀ z ∈ fan, H.Adj x z) → (∀ _ _ : V, True → True) →
      (match fan with | [] => h_41 H c y α | b :: _ => h_41 H c y (c s(x, b))) →
      (∀ i : ℕ, (hi : i + 1 < fan.length) →
        h_41 H c (fan[i]'(Nat.lt_of_succ_lt hi)) (c s(x, fan[i + 1]'hi))) →
      (match fan with
        | [] => True
        | b :: tl => h_41 H c ((b :: tl).getLast (List.cons_ne_nil b tl)) α) →
      h_41 H c x α →
      ∃ c' : Sym2 V → Fin q, h_01 (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) q c'
  | 0, H, _, c, fan, y, α, hlen, hc, _, _, hyx, hnadj, _, _, h0, _, _, hxα => by
    cases fan with
    | nil => classical exact ⟨_, h_65 hc hyx.symm hnadj hxα h0⟩
    | cons _ _ => simp at hlen
  | m + 1, H, q, c, fan, y, α, hlen, hc, hnd, hyn, hyx, hnadj, hadj, htr, h0, hch, hlast, hxα => by
    cases fan with
    | nil => simp at hlen
    | cons b tl =>
      classical
      have hxb : H.Adj x b := hadj b List.mem_cons_self; have hbx : b ≠ x := (H.ne_of_adj hxb).symm
      have hyb : y ≠ b := fun h => hyn (h ▸ List.mem_cons_self); let β := c s(x, b)
      let H₁ := H.deleteEdges {s(x, b)}
      have hdel : h_01 H₁ q c := fun v u₁ u₂ h₁ h₂ => hc v u₁ u₂ h₁.1 h₂.1
      have hxb_free : h_41 H₁ c x β := fun u hu heq => by
        have hub : u = b := by by_contra hne; exact hc x u b hu.1 hxb hne heq
        subst hub; exact (H.deleteEdges_adj.1 hu).2 (Set.mem_singleton _)
      have hyβ_free : h_41 H₁ c y β := fun u hu => h0 u hu.1
      let H₂ := H₁ ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
      let c₂ : Sym2 V → Fin q := fun e => if e = s(x, y) then β else c e
      have hc₂ : h_01 H₂ q c₂ :=
        h_65 hdel hyx.symm (fun h => hnadj h.1) hxb_free hyβ_free
      have hnadj₂ : ¬ H₂.Adj x b := by
        rintro (h | ⟨heq, _⟩)
        · exact (H.deleteEdges_adj.1 h).2 (Set.mem_singleton _)
        · rcases Sym2.eq_iff.1 heq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hyb h.symm; exact hyx.symm h]
      have hsup_eq : H₂ ⊔ SimpleGraph.fromEdgeSet {s(x, b)} =
          H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
        ext u v
        simp only [H₂, H₁, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ((⟨h, _⟩ | h) | ⟨heq, _⟩)
          · exact Or.inl h
          · exact Or.inr h
          · left; rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxb
            · exact hxb.symm
        · rintro (h | h)
          · by_cases he : s(u, v) = s(x, b)
            · exact Or.inr ⟨he, H.ne_of_adj h⟩
            · exact Or.inl (Or.inl ⟨h, he⟩)
          · exact Or.inl (Or.inr h)
      have hfree_lift : ∀ {z : V} {γ : Fin q}, z ≠ x → z ≠ y →
          h_41 H c z γ → h_41 H₂ c₂ z γ := by
        intro z γ hzx hzy hfz u hu; have hne_e : s(z, u) ≠ s(x, y) := fun he => by
          rcases Sym2.eq_iff.1 he with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hzx h; exact hzy h]
        rcases hu with ⟨h, _⟩ | ⟨he, _⟩
        · simpa only [c₂, if_neg hne_e] using hfz u h
        · exact (hne_e he).elim
      have hnd_tl : tl.Nodup := (List.nodup_cons.1 hnd).2
      have hbn_tl : b ∉ tl := (List.nodup_cons.1 hnd).1
      have hyn_tl : y ∉ tl := fun h => hyn (List.mem_cons_of_mem b h)
      have hadj_tl : ∀ z ∈ tl, H₂.Adj x z := fun z hz =>
        Or.inl (H.deleteEdges_adj.2 ⟨hadj z (List.mem_cons_of_mem b hz), fun he => by
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hbn_tl hz
          · exact H.ne_of_adj hxb h⟩)
      have hcx_tl : ∀ z ∈ tl, c₂ s(x, z) = c s(x, z) := fun z hz =>
        if_neg fun he => by
          rcases Sym2.eq_iff.1 he with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hyn_tl hz
          · exact hyx.symm h
      have hαβ : α ≠ β := fun h => hxα b hxb h.symm
      have hxα₂ : h_41 H₂ c₂ x α := fun u hu => by
        by_cases he : s(x, u) = s(x, y)
        · simp only [c₂, if_pos he]; exact hαβ.symm
        · simp only [c₂, if_neg he]; exact hu.elim (fun h => hxα u h.1) (fun h => (he h.1).elim)
      rcases h_51 m H₂ c₂ tl b α (Nat.succ.inj hlen) hc₂ hnd_tl hbn_tl
        hbx hnadj₂ hadj_tl htr
        (by
          cases tl with
          | nil => exact hfree_lift hbx hyb.symm hlast
          | cons d tl' =>
            dsimp only; rw [hcx_tl d List.mem_cons_self]
            exact hfree_lift hbx hyb.symm (hch 0 (by simp)))
        (fun i hi => by
          have hz_m : tl[i]'(Nat.lt_of_succ_lt hi) ∈ tl := List.getElem_mem _
          have hw_m : tl[i + 1]'hi ∈ tl := List.getElem_mem _; rw [hcx_tl _ hw_m]; exact hfree_lift
            (fun h => H.ne_of_adj (hadj _ (List.mem_cons_of_mem b hz_m)) h.symm)
            (fun h => hyn_tl (h ▸ hz_m)) (hch (i + 1) (Nat.succ_lt_succ hi)))
        (by
          cases tl with
          | nil => trivial
          | cons d tl' =>
            have hmem : (d :: tl').getLast (List.cons_ne_nil d tl') ∈ d :: tl' := List.getLast_mem _
            have heq : (b :: d :: tl').getLast (List.cons_ne_nil b _) =
                (d :: tl').getLast (List.cons_ne_nil d tl') :=
              List.getLast_cons (List.cons_ne_nil d tl')
            exact hfree_lift
              (fun h => H.ne_of_adj (hadj _ (List.mem_cons_of_mem b hmem)) h.symm)
              (fun h => hyn_tl (h ▸ hmem)) (heq ▸ hlast))
        hxα₂ with ⟨c', hc'⟩
      exact ⟨c', hsup_eq ▸ hc'⟩
open Finset SimpleGraph in
private lemma h_73 {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {q : ℕ}
    (hdeg : ∀ v : V, H.degree v < q) {x y₀ : V} (hx : x ≠ y₀) (hnadj : ¬ H.Adj x y₀)
    (c₀ : Sym2 V → Fin q) (hc₀ : h_01 H q c₀) :
    ∃ c : Sym2 V → Fin q, h_01 (H ⊔ SimpleGraph.fromEdgeSet {s(x, y₀)}) q c := by
  classical
  have hmax : ∀ (k : ℕ) (rest : List V), k = Fintype.card V - rest.length →
      rest.Nodup → y₀ ∉ rest → (∀ z ∈ rest, H.Adj x z) →
      (match rest with
        | [] => True
        | b :: _ => h_41 H c₀ y₀ (c₀ s(x, b))) →
      (∀ i : ℕ, (hi : i + 1 < rest.length) →
        h_41 H c₀ (rest[i]'(Nat.lt_of_succ_lt hi)) (c₀ s(x, rest[i + 1]'hi))) →
      ∃ c : Sym2 V → Fin q, h_01 (H ⊔ SimpleGraph.fromEdgeSet {s(x, y₀)}) q c := by
    intro k
    induction k with
    | zero =>
      intro rest hk hnd hyn _ _ _; have hle : rest.length < Fintype.card V := by
        have h1 : (insert y₀ rest.toFinset).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [card_insert_of_notMem (by simpa using hyn), List.toFinset_card_of_nodup hnd] at h1
        omega
      omega
    | succ m ih =>
      intro rest hk hnd hyn hadj h0 hchain
      let lastV : V := (y₀ :: rest).getLast (List.cons_ne_nil y₀ rest)
      rcases h_26 H c₀ hc₀ x (hdeg x) with ⟨β, hxβ⟩
      rcases h_26 H c₀ hc₀ lastV (hdeg lastV) with ⟨α, hlastα⟩; by_cases hxα : h_41 H c₀ x α
      · refine h_51 rest.length H c₀ rest y₀ α rfl hc₀ hnd hyn hx.symm hnadj hadj
          (fun _ _ _ => trivial) ?_ hchain ?_ hxα
        · cases rest with
          | nil => exact hlastα
          | cons b tl => exact h0
        · cases hr : rest with
          | nil => trivial
          | cons b tl =>
            have heq : (b :: tl).getLast (List.cons_ne_nil b tl) = lastV := by
              dsimp [lastV]; simp [hr]
            simpa [heq] using hlastα
      · have hex : ∃ w : V, H.Adj x w ∧ c₀ s(x, w) = α := by
          by_contra hno; exact hxα fun w hw heq => hno ⟨w, hw, heq⟩
        rcases hex with ⟨w, hxw, hcw⟩; by_cases hwin : w ∈ rest
        · have hαβ : α ≠ β := fun h => hxβ w hxw (hcw.trans h)
          by_cases hreach : ¬ (h_00 H c₀ α β).Reachable lastV x
          · have hreach' : ¬ (h_00 H c₀ α β).Reachable x lastV := fun h => hreach h.symm
            let c₁ := h_47 H c₀ α β x; have hc₁ : h_01 H q c₁ := h_29 hc₀ α β x
            have hxα₁ : h_41 H c₁ x α := h_17 hc₀ hαβ hxβ
            have hlastα₁ : h_41 H c₁ lastV α :=
              h_03 c₀ α β hreach' hlastα
            rcases List.getElem_of_mem hwin with ⟨j, hj, rfl⟩; let pref : List V := rest.take j
            have hpref_len : pref.length = j := List.length_take_of_le (le_of_lt hj)
            have hpref_nd : pref.Nodup := hnd.sublist (List.take_sublist j rest)
            have hyn_pref : y₀ ∉ pref := fun h => hyn (List.mem_of_mem_take h)
            have hadj_pref : ∀ z ∈ pref, H.Adj x z := fun z hz => hadj z (List.mem_of_mem_take hz)
            have hcol_ne : ∀ i : ℕ, (hi : i < rest.length) → i ≠ j → c₀ s(x, rest[i]'hi) ≠ α := by
              intro i hi hij heq; have hne : rest[i]'hi ≠ rest[j]'hj := fun h =>
                hij ((List.Nodup.getElem_inj_iff hnd).1 h)
              exact hc₀ x (rest[i]'hi) (rest[j]'hj)
                (hadj _ (List.getElem_mem _)) hxw hne (heq.trans hcw.symm)
            have hcol_neβ : ∀ i : ℕ, (hi : i < rest.length) → c₀ s(x, rest[i]'hi) ≠ β :=
              fun i hi => hxβ _ (hadj _ (List.getElem_mem _))
            have hc₁_eq : ∀ i : ℕ, (hi : i < rest.length) → i ≠ j →
                c₁ s(x, rest[i]'hi) = c₀ s(x, rest[i]'hi) := by
              intro i hi hij; dsimp [c₁]; rw [h_15]
              split_ifs <;> simp_all [hcol_ne i hi hij, hcol_neβ i hi]
            let prevV : V := if h0j : j = 0 then y₀ else rest[j - 1]'(by omega)
            have hprevα : h_41 H c₀ prevV α := by
              by_cases h0j : j = 0
              · subst h0j; simp only [prevV, ↓reduceDIte]; cases hr : rest with
                | nil => simp [hr] at hj
                | cons b tl =>
                  have h0' : h_41 H c₀ y₀ (c₀ s(x, b)) := by simpa [hr] using h0
                  have hb : b = rest[0]'hj := by simp [hr]
                  rwa [← hcw, ← hb]
              · simp only [prevV, dif_neg h0j]
                have hc_prev := hchain (j - 1) (by omega); have hidx : j - 1 + 1 = j := by omega
                simpa only [hidx, hcw] using hc_prev
            by_cases hnr_prev : ¬ (h_00 H c₀ α β).Reachable x prevV
            · have hprevα₁ : h_41 H c₁ prevV α :=
                h_03 c₀ α β hnr_prev hprevα
              refine h_51 pref.length H c₁ pref y₀ α rfl hc₁ hpref_nd hyn_pref
                hx.symm hnadj hadj_pref (fun _ _ _ => trivial) ?_ ?_ ?_ hxα₁
              · by_cases h0j : j = 0
                · have hp : pref = [] := by simp [pref, h0j]
                  rw [hp]; simpa [prevV, h0j] using hprevα₁
                · cases hr : rest with
                  | nil => simp [hr] at hj
                  | cons b tl =>
                    cases j with
                    | zero => exact (h0j rfl).elim
                    | succ j' =>
                      simp only [pref, hr, List.take_succ_cons]
                      have h0ne : (0 : ℕ) ≠ j' + 1 := by omega
                      have heq1 : c₁ s(x, b) = c₀ s(x, b) := by
                        simpa [hr] using hc₁_eq 0 (by simp [hr]) h0ne
                      rw [heq1]; have h0b : h_41 H c₀ y₀ (c₀ s(x, b)) := by simpa [hr] using h0
                      exact h_06 c₀ α β x y₀
                        (by simpa [hr] using hcol_ne 0 (by simp [hr]) h0ne)
                        (by simpa [hr] using hcol_neβ 0 (by simp [hr])) h0b
              · intro i hi; rw [hpref_len] at hi; have hi1 : i + 1 < rest.length := by omega
                have hne1 : i + 1 ≠ j := by omega
                simp only [pref, List.getElem_take]; rw [hc₁_eq (i + 1) hi1 hne1]
                exact h_06 c₀ α β x _
                  (hcol_ne (i + 1) hi1 hne1) (hcol_neβ (i + 1) hi1) (hchain i hi1)
              · by_cases h0j : j = 0
                · simp [pref, h0j]
                · cases hp : pref with
                  | nil =>
                    exfalso; have := congrArg List.length hp; simp [hpref_len] at this; omega
                  | cons pb ptl =>
                    have hgl : (pb :: ptl).getLast (List.cons_ne_nil pb ptl) = prevV := by
                      have hne_p : pref ≠ [] := hp ▸ List.cons_ne_nil pb ptl
                      have : pref.getLast hne_p = prevV := by
                        rw [List.getLast_eq_getElem]; simp [pref, prevV, h0j, hpref_len]
                      simpa [hp] using this
                    simpa [hgl] using hprevα₁
            · have hr_xp : (h_00 H c₀ α β).Reachable x prevV :=
                Classical.not_not.1 hnr_prev
              have hnr_ba : ¬ (h_00 H c₀ β α).Reachable lastV x := fun h =>
                hreach (let ⟨p⟩ := h; ⟨p.map ((⟨id,
                  fun e => ⟨e.1, e.2.symm⟩⟩ : h_00 H c₀ β α
                  →g h_00 H c₀ α β))⟩)
              have hnr_lp : ¬ (h_00 H c₀ β α).Reachable lastV prevV := fun h =>
                hreach (Reachable.trans
                  (let ⟨p⟩ := h;
                    ⟨p.map ((⟨id, fun e => ⟨e.1, e.2.symm⟩⟩ : h_00 H c₀ β α
                      →g h_00 H c₀ α β))⟩) hr_xp.symm)
              let c₂ := h_47 H c₀ β α lastV; have hc₂ : h_01 H q c₂ := h_29 hc₀ β α lastV
              have hlastβ₂ : h_41 H c₂ lastV β := h_17 hc₀ hαβ.symm hlastα
              have hxβ₂ : h_41 H c₂ x β :=
                h_03 c₀ β α hnr_ba hxβ
              have hcx_eq : ∀ z : V, H.Adj x z → c₂ s(x, z) = c₀ s(x, z) := fun z hxz => by
                dsimp [c₂]; rw [h_15, if_neg (fun h => hnr_ba h.2)]
              have hprevα₂ : h_41 H c₂ prevV α :=
                h_03 c₀ β α hnr_lp hprevα
              refine h_51 rest.length H c₂ rest y₀ β rfl hc₂ hnd hyn
                hx.symm hnadj hadj (fun _ _ _ => trivial) ?_ ?_ ?_ hxβ₂
              · cases hr : rest with
                | nil => simp [hr] at hj
                | cons b tl =>
                  dsimp only; rw [hcx_eq b (hadj b (by simp [hr]))]
                  by_cases h0j : j = 0
                  · have hb : c₀ s(x, b) = α := by
                      rw [show b = rest[j]'hj by simp [hr, h0j], hcw]
                    rw [hb]; simpa [prevV, h0j] using hprevα₂
                  · exact h_06 c₀ β α lastV y₀
                      (by simpa [hr] using hcol_neβ 0 (by simp [hr]))
                      (by simpa [hr] using hcol_ne 0 (by simp [hr]) (by omega))
                      (by simpa [hr] using h0)
              · intro i hi; rw [hcx_eq _ (hadj _ (List.getElem_mem _))]; by_cases hij : i + 1 = j
                · have hci : c₀ s(x, rest[i + 1]'hi) = α := by
                    rw [show rest[i + 1]'hi = rest[j]'hj by congr 1, hcw]
                  have hpi : rest[i]'(Nat.lt_of_succ_lt hi) = prevV := by
                    have hnj : j ≠ 0 := by omega
                    simp only [prevV, dif_neg hnj]; congr 1; omega
                  rw [hci, hpi]; exact hprevα₂
                · exact h_06 c₀ β α lastV _
                    (hcol_neβ (i + 1) hi) (hcol_ne (i + 1) hi hij) (hchain i hi)
              · have hne_r : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
                cases hrr : rest with
                | nil => exact (hne_r hrr).elim
                | cons rb rtl =>
                  have hgl : (rb :: rtl).getLast (List.cons_ne_nil rb rtl) = lastV := by
                    dsimp [lastV]; simp [hrr]
                  simpa [hgl] using hlastβ₂
          · have hr_xl : (h_00 H c₀ α β).Reachable x lastV :=
              (Classical.not_not.1 hreach).symm
            rcases List.getElem_of_mem hwin with ⟨j, hj, rfl⟩; let pref : List V := rest.take j
            have hpref_len : pref.length = j := List.length_take_of_le (le_of_lt hj)
            have hcol_ne : ∀ i : ℕ, (hi : i < rest.length) → i ≠ j → c₀ s(x, rest[i]'hi) ≠ α := by
              intro i hi hij heq; exact hc₀ x (rest[i]'hi) (rest[j]'hj)
                (hadj _ (List.getElem_mem _)) hxw
                (fun h => hij ((List.Nodup.getElem_inj_iff hnd).1 h)) (heq.trans hcw.symm)
            have hcol_neβ : ∀ i : ℕ, (hi : i < rest.length) → c₀ s(x, rest[i]'hi) ≠ β :=
              fun i hi => hxβ _ (hadj _ (List.getElem_mem _))
            let prevV : V := if h0j : j = 0 then y₀ else rest[j - 1]'(by omega)
            have hprevα : h_41 H c₀ prevV α := by
              by_cases h0j : j = 0
              · subst h0j; simp only [prevV, ↓reduceDIte]; cases hr : rest with
                | nil => simp [hr] at hj
                | cons b tl =>
                  have h0' : h_41 H c₀ y₀ (c₀ s(x, b)) := by simpa [hr] using h0
                  have hb : b = rest[0]'hj := by simp [hr]
                  rwa [← hcw, ← hb]
              · simp only [prevV, dif_neg h0j]
                have hc_prev := hchain (j - 1) (by omega); have hidx : j - 1 + 1 = j := by omega
                simpa only [hidx, hcw] using hc_prev
            have hpl : prevV ≠ lastV := by
              by_cases h0j : j = 0
              · simp only [prevV, h0j, ↓reduceDIte]
                intro heq; have hne_r : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hlv : lastV = rest.getLast hne_r := List.getLast_cons hne_r
                exact hyn (heq ▸ hlv ▸ List.getLast_mem hne_r)
              · simp only [prevV, dif_neg h0j]
                have hne_r : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hlv : lastV = rest[rest.length - 1]'(by omega) :=
                  (List.getLast_cons hne_r).trans (List.getLast_eq_getElem hne_r)
                rw [hlv]; exact fun heq => (by omega : j - 1 ≠ rest.length - 1)
                  ((List.Nodup.getElem_inj_iff hnd).1 heq)
            have hnr_prev : ¬ (h_00 H c₀ α β).Reachable x prevV := by
              intro hr_xp; have hdeg2 : ∀ v : V, (h_00 H c₀ α β).degree v ≤ 2 := by
                intro v; have hsub : ((h_00 H c₀ α β).neighborFinset v).image
                    (fun u => c₀ s(v, u)) ⊆
                    {α, β} := by
                  intro γ hγ; rcases mem_image.1 hγ with ⟨u, hu, rfl⟩
                  rcases ((mem_neighborFinset ..).1 hu).2 with h | h <;> simp [h]
                have hinj : Set.InjOn (fun u => c₀ s(v, u))
                    ((h_00 H c₀ α β).neighborFinset v) := fun u₁ h₁ u₂ h₂ heq => by
                  by_contra hne
                  exact hc₀ v u₁ u₂ ((mem_neighborFinset ..).1 h₁).1
                    ((mem_neighborFinset ..).1 h₂).1 hne heq
                calc (h_00 H c₀ α β).degree v
                    = ((h_00 H c₀ α β).neighborFinset v).card :=
                      ((h_00 H c₀ α β).card_neighborFinset_eq_degree v).symm
                  _ = (((h_00 H c₀ α β).neighborFinset v).image
                        (fun u => c₀ s(v, u))).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ ({α, β} : Finset (Fin q)).card := card_le_card hsub
                  _ ≤ 2 := Finset.card_le_two
              have hdeg1 : ∀ {v : V}, (h_41 H c₀ v α ∨ h_41 H c₀ v β) →
                  (h_00 H c₀ α β).degree v ≤ 1 := by
                intro v hfv; let γ₀ : Fin q := if h_41 H c₀ v α then β else α
                have hsub : ((h_00 H c₀ α β).neighborFinset v).image
                    (fun u => c₀ s(v, u)) ⊆ {γ₀} := by
                  intro γ hγ; rcases mem_image.1 hγ with ⟨u, hu, rfl⟩
                  rcases (mem_neighborFinset ..).1 hu with ⟨huH, hcol⟩
                  simp only [mem_singleton, γ₀]; by_cases hfa : h_41 H c₀ v α
                  · simp [hfa, hcol.resolve_left (hfa u huH)]
                  · have hfb : h_41 H c₀ v β := hfv.resolve_left hfa
                    simp [hfa, hcol.resolve_right (hfb u huH)]
                have hinj : Set.InjOn (fun u => c₀ s(v, u))
                    ((h_00 H c₀ α β).neighborFinset v) := fun u₁ h₁ u₂ h₂ heq => by
                  by_contra hne
                  exact hc₀ v u₁ u₂ ((mem_neighborFinset ..).1 h₁).1
                    ((mem_neighborFinset ..).1 h₂).1 hne heq
                calc (h_00 H c₀ α β).degree v
                    = (((h_00 H c₀ α β).neighborFinset v).image
                        (fun u => c₀ s(v, u))).card := by
                      rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree]
                  _ ≤ ({γ₀} : Finset (Fin q)).card := card_le_card hsub
                  _ = 1 := card_singleton γ₀
              let K := h_00 H c₀ α β
              have hthree : ∀ {a b d : V}, a ≠ b → a ≠ d → b ≠ d →
                  K.degree a ≤ 1 → K.degree b ≤ 1 → K.degree d ≤ 1 →
                  K.Reachable a b → ¬ K.Reachable a d := by
                intro a b d hab had hbd hda hdb hdd hrab hrad
                rcases hrab.exists_isPath with ⟨p₁, hp₁⟩; rcases hrad.exists_isPath with ⟨p₂, hp₂⟩
                have hind_p : ∀ {s t₁ t₂ : V} (q₁ : K.Walk s t₁) (q₂ : K.Walk s t₂),
                    q₁.IsPath → q₂.IsPath →
                    (∀ u, K.degree u ≤ 2) → K.degree t₁ ≤ 1 → K.degree t₂ ≤ 1 →
                    (∀ prev : V, prev ∈ q₁.support.tail → False) ∨ True →
                    (K.degree s ≤ 1 → 0 < q₁.length → 0 < q₂.length → t₁ = t₂) := by
                  intro s t₁ t₂ q₁
                  induction q₁ with
                  | nil => intro _ _ _ _ _ _ _ _ h; exact (Nat.lt_irrefl 0 h).elim
                  | @cons s m₁ t₁ hs₁ r₁ ihr =>
                    intro q₂ hp₁' hp₂' hd2 hdt1 hdt2 _ hds _ hq2; cases q₂ with
                    | nil => exact (Nat.lt_irrefl 0 hq2).elim
                    | @cons s m₂ t₂ hs₂ r₂ =>
                      have hm12 : m₁ = m₂ := by
                        by_contra hne; have hcard : ({m₁, m₂} : Finset V).card ≤ K.degree s := by
                          rw [← K.card_neighborFinset_eq_degree s]
                          refine card_le_card fun z hz => ?_
                          simp only [mem_insert, mem_singleton] at hz
                          rw [K.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption
                        rw [card_pair hne] at hcard; omega
                      subst hm12; have step_unique : ∀ {p cur e₁ e₂ : V}
                          (w₁ : K.Walk cur e₁) (w₂ : K.Walk cur e₂),
                          K.Adj p cur → w₁.IsPath → w₂.IsPath →
                          p ∉ w₁.support → p ∉ w₂.support →
                          K.degree e₁ ≤ 1 → K.degree e₂ ≤ 1 → e₁ = e₂ := by
                        intro p cur e₁ e₂ w₁
                        induction w₁ generalizing p e₂ with
                        | @nil cur =>
                          intro w₂ hpc _ _ _ hp2 hde1 _; cases w₂ with
                          | nil => rfl
                          | @cons _ n₂ e₂ hcn _ =>
                            have hpn : p ≠ n₂ := fun h => by
                              rw [h, Walk.support_cons] at hp2
                              exact hp2 (List.mem_cons_of_mem _ (Walk.start_mem_support _))
                            have hc2 : ({p, n₂} : Finset V).card ≤ K.degree cur := by
                              rw [← K.card_neighborFinset_eq_degree cur]
                              refine card_le_card fun z hz => ?_
                              simp only [mem_insert, mem_singleton] at hz
                              rcases hz with rfl | rfl
                              · exact (K.mem_neighborFinset _ _).2 hpc.symm
                              · exact (K.mem_neighborFinset _ _).2 hcn
                            rw [card_pair hpn] at hc2
                            exact absurd (hc2.trans hde1) (Nat.not_succ_le_self 1)
                        | @cons cur n₁ e₁ hcn₁ w₁' ihw =>
                          intro w₂ hpc hpw1 hpw2 hp1 hp2 hde1 hde2; cases w₂ with
                          | nil =>
                            have hpn : p ≠ n₁ := fun h => by
                              rw [h, Walk.support_cons] at hp1
                              exact hp1 (List.mem_cons_of_mem _ (Walk.start_mem_support _))
                            have hc2 : ({p, n₁} : Finset V).card ≤ K.degree cur := by
                              rw [← K.card_neighborFinset_eq_degree cur]
                              refine card_le_card fun z hz => ?_
                              simp only [mem_insert, mem_singleton] at hz
                              rcases hz with rfl | rfl
                              · exact (K.mem_neighborFinset _ _).2 hpc.symm
                              · exact (K.mem_neighborFinset _ _).2 hcn₁
                            rw [card_pair hpn] at hc2
                            exact absurd (hc2.trans hde2) (Nat.not_succ_le_self 1)
                          | @cons _ n₂ e₂ hcn₂ w₂' =>
                            have hpn₁ : p ≠ n₁ := fun h => by
                              rw [h, Walk.support_cons] at hp1
                              exact hp1 (List.mem_cons_of_mem _ (Walk.start_mem_support _))
                            have hpn₂ : p ≠ n₂ := fun h => by
                              rw [h, Walk.support_cons] at hp2
                              exact hp2 (List.mem_cons_of_mem _ (Walk.start_mem_support _))
                            have hn12 : n₁ = n₂ := by
                              by_contra hne
                              have hc3 : ({p, n₁, n₂} : Finset V).card ≤ K.degree cur := by
                                rw [← K.card_neighborFinset_eq_degree cur]
                                refine card_le_card fun z hz => ?_
                                simp only [mem_insert, mem_singleton] at hz
                                rcases hz with rfl | rfl | rfl
                                · exact (mem_neighborFinset ..).2 (hpc.symm)
                                · exact (mem_neighborFinset ..).2 hcn₁
                                · exact (mem_neighborFinset ..).2 hcn₂
                              have hcard3 : ({p, n₁, n₂} : Finset V).card = 3 := by
                                rw [card_insert_of_notMem (by simp [hpn₁, hpn₂]), card_pair hne]
                              have := hd2 cur; omega
                            subst hn12; exact ihw w₂' hcn₁ hpw1.of_cons hpw2.of_cons
                              (((Walk.cons_isPath_iff hcn₁ _).1 hpw1).2)
                              (((Walk.cons_isPath_iff hcn₂ _).1 hpw2).2)
                              hde1 hde2
                      have _ := ihr; exact step_unique r₁ r₂ hs₁ hp₁'.of_cons hp₂'.of_cons
                        (((Walk.cons_isPath_iff hs₁ _).1 hp₁').2)
                        (((Walk.cons_isPath_iff hs₂ _).1 hp₂').2)
                        hdt1 hdt2
                exact hbd (hind_p p₁ p₂ hp₁ hp₂ hdeg2 hdb hdd (Or.inr trivial) hda
                  (by cases p₁ with | nil => exact (hab rfl).elim | cons => simp)
                  (by cases p₂ with | nil => exact (had rfl).elim | cons => simp))
              have hxl : x ≠ lastV := by
                intro rfl; by_cases hr0 : rest = []
                · simp [lastV, hr0] at hx
                · have hlv : lastV ∈ rest := by
                    dsimp [lastV]; rw [List.getLast_cons hr0]; exact List.getLast_mem hr0
                  exact H.ne_of_adj (hadj lastV hlv) rfl
              have hxp : x ≠ prevV := by
                by_cases h0j : j = 0
                · simp [prevV, h0j, hx]
                · simp only [prevV, dif_neg h0j]
                  exact fun h => H.ne_of_adj (hadj _ (List.getElem_mem _)) h
              exact hthree hxl hxp hpl.symm
                (hdeg1 (Or.inr hxβ)) (hdeg1 (Or.inl hlastα)) (hdeg1 (Or.inl hprevα))
                hr_xl hr_xp
            let c₁ := h_47 H c₀ α β x; have hc₁ : h_01 H q c₁ := h_29 hc₀ α β x
            have hxα₁ : h_41 H c₁ x α := h_17 hc₀ hαβ hxβ
            have hprevα₁ : h_41 H c₁ prevV α :=
              h_03 c₀ α β hnr_prev hprevα
            have hc₁_eq : ∀ i : ℕ, (hi : i < rest.length) → i ≠ j →
                c₁ s(x, rest[i]'hi) = c₀ s(x, rest[i]'hi) := by
              intro i hi hij; dsimp [c₁]; rw [h_15]
              split_ifs <;> simp_all [hcol_ne i hi hij, hcol_neβ i hi]
            refine h_51 pref.length H c₁ pref y₀ α rfl hc₁
              (hnd.sublist (List.take_sublist j rest))
              (fun h => hyn (List.mem_of_mem_take h)) hx.symm hnadj
              (fun z hz => hadj z (List.mem_of_mem_take hz)) (fun _ _ _ => trivial) ?_ ?_ ?_ hxα₁
            · by_cases h0j : j = 0
              · simp [pref, h0j]; simpa [prevV, h0j] using hprevα₁
              · cases hr : rest with
                | nil => simp [hr] at hj
                | cons b tl =>
                  cases j with
                  | zero => exact (h0j rfl).elim
                  | succ j' =>
                    simp only [pref, hr, List.take_succ_cons]
                    have h0ne : (0 : ℕ) ≠ j' + 1 := by omega
                    have heq1 : c₁ s(x, b) = c₀ s(x, b) := by
                      simpa [hr] using hc₁_eq 0 (by simp [hr]) h0ne
                    rw [heq1]; have h0b : h_41 H c₀ y₀ (c₀ s(x, b)) := by simpa [hr] using h0
                    exact h_06 c₀ α β x y₀
                      (by simpa [hr] using hcol_ne 0 (by simp [hr]) h0ne)
                      (by simpa [hr] using hcol_neβ 0 (by simp [hr])) h0b
            · intro i hi; rw [hpref_len] at hi; have hi1 : i + 1 < rest.length := by omega
              have hne1 : i + 1 ≠ j := by omega
              simp only [pref, List.getElem_take]; rw [hc₁_eq (i + 1) hi1 hne1]
              exact h_06 c₀ α β x _
                (hcol_ne (i + 1) hi1 hne1) (hcol_neβ (i + 1) hi1) (hchain i hi1)
            · by_cases h0j : j = 0
              · simp [pref, h0j]
              · cases hp : pref with
                | nil =>
                  exfalso; have := congrArg List.length hp; simp [hpref_len] at this; omega
                | cons pb ptl =>
                  have hgl : (pb :: ptl).getLast (List.cons_ne_nil pb ptl) = prevV := by
                    have hne_p : pref ≠ [] := hp ▸ List.cons_ne_nil pb ptl
                    have : pref.getLast hne_p = prevV := by
                      rw [List.getLast_eq_getElem]; simp [pref, prevV, h0j, hpref_len]
                    simpa [hp] using this
                  simpa [hgl] using hprevα₁
        · have hwy : w ≠ y₀ := fun h => hnadj (h ▸ hxw)
          let rest' := rest ++ [w]; have hlen' : m = Fintype.card V - rest'.length := by
            simp [rest']; omega
          have hnd' : rest'.Nodup := List.nodup_append.2
            ⟨hnd, List.nodup_singleton w, fun a ha b hb heq => by
              simp only [List.mem_singleton] at hb; subst hb heq; exact hwin ha⟩
          have hyn' : y₀ ∉ rest' := by simp [rest', hyn, hwy.symm]
          have hadj' : ∀ z ∈ rest', H.Adj x z := by
            intro z hz; rcases List.mem_append.1 hz with h | h
            · exact hadj z h
            · simp only [List.mem_singleton] at h; exact h ▸ hxw
          have h0' : h_41 H c₀ y₀ (c₀ s(x, (rest ++ [w]).head
              (List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil w [])))) := by
            cases hr : rest with
            | nil =>
              simp only [List.nil_append, List.head_cons]; rw [hcw]; simpa [lastV, hr] using hlastα
            | cons b tl =>
              simpa [hr] using h0
          have hchain' : ∀ i : ℕ, (hi : i + 1 < rest'.length) →
              h_41 H c₀ (rest'[i]'(Nat.lt_of_succ_lt hi)) (c₀ s(x, rest'[i + 1]'hi)) := by
            intro i hi; have hlr : rest'.length = rest.length + 1 := by simp [rest']
            by_cases hlt : i + 1 < rest.length
            · simp only [rest', List.getElem_append_left (Nat.lt_of_succ_lt hlt),
                List.getElem_append_left hlt]
              exact hchain i hlt
            · have hieq : i + 1 = rest.length := by omega
              have hilt : i < rest.length := by omega
              have hne_r : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
              have h1 : rest'[i]'(Nat.lt_of_succ_lt hi) = lastV := by
                simp only [rest', List.getElem_append_left hilt]
                have hlv : lastV = rest[rest.length - 1]'(by omega) :=
                  (List.getLast_cons hne_r).trans (List.getLast_eq_getElem hne_r)
                rw [hlv]; congr 1; omega
              have h2 : rest'[i + 1]'hi = w := by
                simp [rest', hieq]
              rw [h1, h2, hcw]; exact hlastα
          refine ih rest' hlen' hnd' hyn' hadj' ?_ hchain'
          cases hr' : rest' with
          | nil => trivial
          | cons b' tl' =>
            have hb' : b' = (rest ++ [w]).head
                (List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil w [])) := by
              change rest ++ [w] = b' :: tl' at hr'; simp [hr']
            rwa [hb']
  exact hmax (Fintype.card V) [] (by simp) List.nodup_nil (by simp) (by simp) trivial
    (fun _ h => by simp at h)
open SimpleGraph in
private lemma h_37 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ c : Sym2 V → Fin (G.maxDegree + 1), h_01 G (G.maxDegree + 1) c := by
  classical
  set q := G.maxDegree + 1
  have hind : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      H.edgeFinset.card = m → ∃ c : Sym2 V → Fin q, h_01 H q c := by
    intro m
    induction m with
    | zero =>
      intro H _ _ hm; have hemp : H.edgeFinset = ∅ := Finset.card_eq_zero.1 hm
      refine ⟨fun _ => ⟨0, by omega⟩, fun v u₁ _ h₁ => ?_⟩
      have : s(v, u₁) ∈ H.edgeFinset := mem_edgeFinset.2 h₁
      simp [hemp] at this
    | succ k ih =>
      intro H _ hHG hm; rcases Finset.card_pos.1 (by omega : 0 < H.edgeFinset.card) with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_adj : H.Adj x y := mem_edgeFinset.1 he
        have hxy : x ≠ y := H.ne_of_adj hxy_adj; let H' : SimpleGraph V := H.deleteEdges {s(x, y)}
        have hH'G : H' ≤ G := (H.deleteEdges_le _).trans hHG
        have hcard : H'.edgeFinset.card = k := by
          have : H'.edgeFinset = H.edgeFinset.erase s(x, y) := by
            ext f; simp [H', mem_edgeFinset, Set.mem_singleton_iff, and_comm]
          rw [this, Finset.card_erase_of_mem he, hm]; omega
        rcases ih H' hH'G hcard with ⟨c₀, hc₀⟩; have hdeg : ∀ v : V, H'.degree v < q := fun v =>
          Nat.lt_succ_of_le ((SimpleGraph.degree_le_of_le hH'G).trans
            (G.degree_le_maxDegree v))
        rcases h_73 H' hdeg hxy
          (fun h => (H.deleteEdges_adj.1 h).2 (Set.mem_singleton _))
          c₀ hc₀ with ⟨c, hc⟩
        have hsup : H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H := by
          ext u v
          simp only [H', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
            SimpleGraph.fromEdgeSet_adj]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h with ⟨h, _⟩ | ⟨heq, _⟩
            · exact h
            · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hxy_adj
              · exact (hxy_adj).symm
          · by_cases heq : s(u, v) = s(x, y)
            · exact Or.inr ⟨heq, H.ne_of_adj h⟩
            · exact Or.inl ⟨h, heq⟩
        exact ⟨c, hsup ▸ hc⟩
  exact hind G.edgeFinset.card G le_rfl rfl

/-- Sharp general Vizing upper bounds on weak local and local deficiency: for every finite simple
graph `G`, `def_wloc(G) <= def_loc(G) <= Delta(G) - 1` (and `<= |V(G)| - 2`). -/
theorem vizing_localDef_upper_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    weakLocalDef G ≤ localDef G ∧ localDef G ≤ G.maxDegree - 1 ∧
    localDef G ≤ Fintype.card V - 2 := by
  rcases h_37 G with ⟨c, hc⟩
  have h1 : localDef G ≤ G.maxDegree - 1 := by
    have := h_22 G hc; omega
  have h2 : localDef G ≤ Fintype.card V - 2 := by
    by_cases hΔ : G.maxDegree = 0
    · omega
    · have _ : Nonempty V := by
        by_contra hne; rw [not_nonempty_iff] at hne
        exact hΔ (G.maxDegree_eq_zero_iff.2 (by ext v; exact (IsEmpty.false v).elim))
      rcases G.exists_maximal_degree_vertex with ⟨v, hv⟩; have := G.degree_lt_card_verts v; omega
  exact ⟨(deficiency_hierarchy_and_zero_iff G).1, h1, h2⟩

/-- Sharp bipartite Konig upper bounds on weak local and local deficiency: for every finite simple
bipartite graph `G`, `def_wloc(G) <= def_loc(G) <= Delta(G) - 2` (and `<= |V(G)| - 3`), and every
finite simple bipartite graph with `Delta(G) <= 2` is interval edge colorable. -/
theorem konig_bipartite_localDef_upper_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    weakLocalDef G ≤ localDef G ∧ localDef G ≤ G.maxDegree - 2 ∧
    localDef G ≤ Fintype.card V - 3 ∧ (G.maxDegree ≤ 2 → IsIntervalColorable G) := by
  have h1 : localDef G ≤ G.maxDegree - 2 := by
    by_cases h0 : 0 < G.maxDegree
    · rcases h_66 G hbip h0 with ⟨c, hc⟩; exact h_22 G hc
    · refine h_43 G ((h_02 G (fun _ => 0)).2 fun v u _ h₁ => by
        have : 0 < G.degree v := Finset.card_pos.2 ⟨u, (G.mem_neighborFinset v u).2 h₁⟩
        have := G.degree_le_maxDegree v; omega) fun v => ?_
      have hemp : incidentColorFinset G (fun _ => 0) v = ∅ := by
        ext z; simp only [h_40, incidentColors, Set.mem_ofPred_eq,
          Finset.notMem_empty, iff_false]; rintro ⟨u, hu, _⟩
        have : 0 < G.degree v := Finset.card_pos.2 ⟨u, (G.mem_neighborFinset v u).2 hu⟩
        have := G.degree_le_maxDegree v; omega
      simp [finsetLocalDef, hemp]
  have hlt : ∀ v : V, G.degree v < Fintype.card V := G.degree_lt_card_verts
  have h2 : localDef G ≤ Fintype.card V - 3 := by
    by_cases hΔ : G.maxDegree = 0
    · omega
    · have _ : Nonempty V := by
        by_contra hne; rw [not_nonempty_iff] at hne
        exact hΔ (G.maxDegree_eq_zero_iff.2 (by ext v; exact (IsEmpty.false v).elim))
      rcases G.exists_maximal_degree_vertex with ⟨v, hv⟩; have := G.degree_lt_card_verts v; omega
  have h3 : G.maxDegree ≤ 2 → IsIntervalColorable G := fun hle =>
    (deficiency_hierarchy_and_zero_iff G).2.2.2.1.1 (by omega)
  exact ⟨(deficiency_hierarchy_and_zero_iff G).1, h1, h2, h3⟩

private lemma h_67 {A : Set ℤ} {lo hi : ℤ} {par : ℤ}
    (hcov : ∀ t : ℤ, lo ≤ t → t ≤ hi → 2 * t + par ∈ A)
    (hsub : ∀ x ∈ A, 2 * lo + par - 1 ≤ x ∧ x ≤ 2 * hi + par + 1) :
    SetWeakLocalDefLe A 1 := by
  intro a ha b hb x hax hxb
  have h1 := hsub a ha
  have h2 := hsub b hb
  let t : ℤ := if (x - par) % 2 = 0 then (x - par) / 2 else (x + 1 - par) / 2
  have ht_val : 2 * t + par = x ∨ 2 * t + par = x + 1 := by
    dsimp only [t]; split_ifs <;> omega
  have ht_lo : lo ≤ t := by omega
  have ht_hi : t ≤ hi := by omega
  exact ⟨2 * t + par, hcov t ht_lo ht_hi, by omega, by omega⟩
private lemma h_69 {A : Set ℤ} {e₀ e₁ o₀ o₁ : ℤ}
    (he : ∀ t : ℤ, e₀ ≤ t → t ≤ e₁ → 2 * t ∈ A)
    (ho : ∀ t : ℤ, o₀ ≤ t → t ≤ o₁ → 2 * t - 1 ∈ A)
    (hsub : ∀ x ∈ A, (∃ t, e₀ ≤ t ∧ t ≤ e₁ ∧ x = 2 * t) ∨ (∃ t, o₀ ≤ t ∧ t ≤ o₁ ∧ x = 2 * t - 1))
    (hlo : e₀ ≤ e₁) (hseam : o₀ ≤ o₁ → e₀ ≤ o₀ ∧ o₀ ≤ e₁ + 1) :
    SetWeakLocalDefLe A 1 := by
  intro a ha b hb x hax hxb
  have ha_lo : 2 * e₀ - 1 ≤ a := by
    rcases hsub a ha with ⟨t, ht₁, _, rfl⟩ | ⟨t, ht₁, ht₂, rfl⟩
    · omega
    · have := (hseam (ht₁.trans ht₂)).1; omega
  have hb_hi : b ≤ max (2 * e₁) (if o₀ ≤ o₁ then 2 * o₁ - 1 else 2 * e₁) := by
    rcases hsub b hb with ⟨t, _, ht₂, rfl⟩ | ⟨t, ht₁, ht₂, rfl⟩
    · exact le_max_of_le_left (by omega)
    · refine le_max_of_le_right ?_
      rw [if_pos (ht₁.trans ht₂)]; omega
  by_cases hxe : x ≤ 2 * e₁
  · let t : ℤ := if x % 2 = 0 then x / 2 else (x + 1) / 2; by_cases hte : t ≤ e₁
    · exact ⟨2 * t, he t (by omega) hte, by dsimp only [t]; split_ifs <;> omega,
        by dsimp only [t]; split_ifs <;> omega⟩
    · have hx2e : x = 2 * e₁ - 1 ∨ x = 2 * e₁ := by dsimp [t] at hte; split_ifs at hte <;> omega
      exact ⟨2 * e₁, he e₁ hlo le_rfl, by omega, by omega⟩
  · have hoo : o₀ ≤ o₁ := by
      by_contra hno; rw [if_neg hno, max_self] at hb_hi; omega
    rw [if_pos hoo] at hb_hi; have hs := hseam hoo
    let t : ℤ := if x % 2 ≠ 0 then (x + 1) / 2 else (x + 2) / 2
    exact ⟨2 * t - 1, ho t (by dsimp only [t]; split_ifs <;> omega)
      (by dsimp only [t]; split_ifs <;> omega),
      by dsimp only [t]; split_ifs <;> omega, by dsimp only [t]; split_ifs <;> omega⟩
private lemma h_23 {r : ℕ} (sz : Fin r → ℕ)
    (col : ∀ (s t : Fin r), Fin (sz s) → Fin (sz t) → ℤ)
    (hsym : ∀ s t i j, s ≠ t → col s t i j = col t s j i)
    (hinj : ∀ (s t₁ t₂ : Fin r) (i : Fin (sz s)) (j₁ : Fin (sz t₁)) (j₂ : Fin (sz t₂)),
      s ≠ t₁ → s ≠ t₂ → col s t₁ i j₁ = col s t₂ i j₂ →
      (⟨t₁, j₁⟩ : Σ u, Fin (sz u)) = ⟨t₂, j₂⟩) :
    ∃ f : Sym2 (Σ s : Fin r, Fin (sz s)) → ℤ,
      IsProperEdgeColoring (completeMultipartiteGraph sz) f ∧
      ∀ (s : Fin r) (i : Fin (sz s)), incidentColors (completeMultipartiteGraph sz) f ⟨s, i⟩ =
          {x : ℤ | ∃ (t : Fin r) (_ : s ≠ t) (j : Fin (sz t)), col s t i j = x} := by
  let f : Sym2 (Σ s : Fin r, Fin (sz s)) → ℤ :=
    Sym2.lift ⟨fun u v => if u.1 = v.1 then 0 else col u.1 v.1 u.2 v.2, fun u v => by
        by_cases h : u.1 = v.1
        · simp [h]
        · have h' : v.1 ≠ u.1 := Ne.symm h
          simp [h, h', hsym u.1 v.1 u.2 v.2 h]⟩
  refine ⟨f, ?_, fun s i => ?_⟩
  · rw [h_02]; intro u v₁ v₂ h₁ h₂ hne heq; have h₁' : u.1 ≠ v₁.1 := h₁
    have h₂' : u.1 ≠ v₂.1 := h₂; dsimp [f] at heq; simp only [if_neg h₁', if_neg h₂'] at heq
    exact hne (hinj u.1 v₁.1 v₂.1 u.2 v₁.2 v₂.2 h₁' h₂' heq)
  · ext x
    simp only [incidentColors, completeMultipartiteGraph, Set.mem_ofPred_eq, f, Sym2.lift_mk]
    constructor
    · rintro ⟨⟨t, j⟩, hst, rfl⟩
      exact ⟨t, hst, j, (if_neg hst).symm⟩
    · rintro ⟨t, hst, j, rfl⟩
      exact ⟨⟨t, j⟩, hst, if_neg hst⟩
private lemma h_27 {n : ℕ} (hn : 0 < n) (a m : ℕ) (hm : m < n) :
    ∃ b : Fin n, (a + b.1) % n = m := by
  let b : ℕ := (m + n - a % n) % n
  refine ⟨⟨b, Nat.mod_lt _ hn⟩, ?_⟩
  have h1 : a % n < n := Nat.mod_lt a hn
  have h2 : (a + b) % n = (a % n + (m + n - a % n)) % n := by
    dsimp [b]; rw [Nat.add_mod a, Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
  rw [h2, show a % n + (m + n - a % n) = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
private lemma h_42 {n : ℕ} (a : ℕ) {b₁ b₂ : Fin n}
    (h : (a + b₁.1) % n = (a + b₂.1) % n) : b₁ = b₂ :=
  Fin.ext (by
    have h1 := b₁.2; have h2 := b₂.2; have ha := Nat.mod_lt a (by omega : 0 < n)
    have he : (a % n + b₁.1) % n = (a % n + b₂.1) % n := by
      rwa [Nat.add_mod a, Nat.add_mod a, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
    have eq1 : (a % n + b₁.1) % n =
        if a % n + b₁.1 < n then a % n + b₁.1 else a % n + b₁.1 - n := by
      split_ifs with c
      · exact Nat.mod_eq_of_lt c
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have eq2 : (a % n + b₂.1) % n =
        if a % n + b₂.1 < n then a % n + b₂.1 else a % n + b₂.1 - n := by
      split_ifs with c
      · exact Nat.mod_eq_of_lt c
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [eq1, eq2] at he; split_ifs at he <;> omega)
private lemma h_09 {A : Set ℤ} (lo hi : ℤ)
    (hbd : ∀ z ∈ A, lo ≤ z ∧ z ≤ hi)
    (hno : ∀ x : ℤ, lo ≤ x → x + 1 ≤ hi → x ∈ A ∨ x + 1 ∈ A) :
    SetWeakLocalDefLe A 1 := by
  intro p hp q hq x hpx hxq
  have hp' := hbd p hp
  have hq' := hbd q hq
  rcases hno x (by omega) (by omega) with hx | hx1
  · exact ⟨x, hx, by omega, by omega⟩
  · exact ⟨x + 1, hx1, by omega, by omega⟩

open Finset in
private lemma h_28 {r : ℕ} (sz : Fin r → ℕ)
    (hr2 : 2 ≤ r) (hpos : ∀ s : Fin r, 1 ≤ sz s)
    (hmax : ∀ s : Fin r, sz s ≤ sz ⟨0, by omega⟩) :
    weakLocalDef (completeMultipartiteGraph sz) ≤ 1 := by
  classical
  let s0 : Fin r := ⟨0, by omega⟩
  let a : ℕ := sz s0
  let N : ℕ := ∑ s : Fin r, sz s
  let off : Fin r → ℕ := fun s => ∑ t ∈ univ.filter (· < s), sz t
  let idx : (Σ s : Fin r, Fin (sz s)) → ℕ := fun u => off u.1 + u.2.1
  have hoff_add : ∀ s : Fin r, off s + sz s + ∑ t ∈ univ.filter (s < ·), sz t = N := fun s => by
    have hsplit : (univ : Finset (Fin r)) = (univ.filter (· < s) ∪ {s}) ∪ univ.filter (s < ·) := by
      ext t; simp only [mem_univ, mem_union, mem_filter, mem_singleton, true_and, true_iff]
      rcases lt_trichotomy t s with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hd1 : Disjoint (univ.filter (· < s)) ({s} : Finset (Fin r)) := by
      simp [Finset.disjoint_singleton_right]
    have hd2 : Disjoint (univ.filter (· < s) ∪ {s}) (univ.filter (s < ·)) := by
      rw [disjoint_left]
      intro t ht1 ht2; simp only [mem_union, mem_filter, mem_singleton] at ht1 ht2
      rcases ht1 with ⟨_, h⟩ | rfl
      · exact lt_irrefl _ (lt_trans h ht2.2)
      · exact lt_irrefl _ ht2.2
    dsimp [N, off]
    conv_rhs => rw [hsplit]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hoff_mono : ∀ {s t : Fin r}, s < t → off s + sz s ≤ off t := fun {s t} hst => by
    have hsub : insert s (univ.filter (· < s)) ⊆ univ.filter (· < t) := by
      intro u hu; simp only [mem_insert, mem_filter, mem_univ, true_and] at hu ⊢
      rcases hu with rfl | hu
      · exact hst
      · exact lt_trans hu hst
    have hns : s ∉ univ.filter (· < s) := by simp
    calc off s + sz s = ∑ u ∈ insert s (univ.filter (· < s)), sz u := by
          rw [sum_insert hns, add_comm]
      _ ≤ off t := Finset.sum_le_sum_of_subset hsub
  have hidx_lt : ∀ u, idx u < N := fun u => by
    have := hoff_add u.1; have := u.2.2; dsimp [idx]; omega
  let idxFin : (Σ s : Fin r, Fin (sz s)) → Fin N := fun u => ⟨idx u, hidx_lt u⟩
  have hidx_inj : Function.Injective idx := fun u v huv => by
    rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
    · have := hoff_mono hlt; have := u.2.2; dsimp [idx] at huv; omega
    · rcases u with ⟨su, iu⟩; rcases v with ⟨sv, iv⟩; dsimp only at heq; subst heq
      dsimp only [idx] at huv; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel huv)))
    · have := hoff_mono hgt; have := v.2.2; dsimp [idx] at huv; omega
  have hbij : Function.Bijective idxFin := by
    refine (Fintype.bijective_iff_injective_and_card idxFin).2
      ⟨fun u v h => hidx_inj (congrArg Fin.val h), ?_⟩
    simp [Fintype.card_sigma, N]
  let eIdx : (Σ s : Fin r, Fin (sz s)) ≃ Fin N := Equiv.ofBijective idxFin hbij
  have hoff0 : off s0 = 0 := by
    have hemp : univ.filter (· < s0) = ∅ := by
      ext t; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def, s0]; omega
    dsimp [off]; rw [hemp, Finset.sum_empty]
  have hpart_iff : ∀ (s : Fin r) (k : Fin N),
      (eIdx.symm k).1 = s ↔ off s ≤ k.1 ∧ k.1 < off s + sz s := fun s k => by
    have hk : idx (eIdx.symm k) = k.1 := congrArg Fin.val (eIdx.apply_symm_apply k); constructor
    · intro hs; subst hs; rw [← hk]; dsimp [idx]; have := (eIdx.symm k).2.2; omega
    · rintro ⟨hlo, hhi⟩
      let u := eIdx.symm k; rcases lt_trichotomy u.1 s with hlt | heq | hgt
      · have h1 := hoff_mono hlt; have h2 := u.2.2; have h3 : off u.1 + u.2.1 = k.1 := hk; omega
      · exact heq
      · have h1 := hoff_mono hgt; have h3 : off u.1 + u.2.1 = k.1 := hk; omega
  have ha_lt_N : a < N := by
    have h := hoff_mono (show s0 < ⟨1, by omega⟩ by simp [Fin.lt_def, s0])
    have := hoff_add ⟨1, by omega⟩; have := hpos ⟨1, by omega⟩; omega
  have ha1 : 1 ≤ a := hpos s0
  by_cases hle2a : N ≤ 2 * a
  · let col : ∀ s t : Fin r, Fin (sz s) → Fin (sz t) → ℤ := fun s t i j =>
      let p := idx ⟨s, i⟩; let q := idx ⟨t, j⟩
      if p < a then 2 * ((p : ℤ) + ((q - a : ℕ) : ℤ))
      else if q < a then 2 * ((q : ℤ) + ((p - a : ℕ) : ℤ))
      else 2 * (((p - a : ℕ) : ℤ) + ((q - a : ℕ) : ℤ)) + 1
    rcases h_23 sz col
      (fun s t i j hst => by
        dsimp only [col]; by_cases hp : idx ⟨s, i⟩ < a <;> by_cases hq : idx ⟨t, j⟩ < a
        · have hs : s = s0 := by
            have := (hpart_iff s0 ⟨idx ⟨s, i⟩, hidx_lt ⟨s, i⟩⟩).2
              ⟨by simp [hoff0], by dsimp [a] at hp; simpa [hoff0] using hp⟩
            simpa [eIdx, idxFin] using this
          have ht : t = s0 := by
            have := (hpart_iff s0 ⟨idx ⟨t, j⟩, hidx_lt ⟨t, j⟩⟩).2
              ⟨by simp [hoff0], by dsimp [a] at hq; simpa [hoff0] using hq⟩
            simpa [eIdx, idxFin] using this
          exact absurd (hs.trans ht.symm) hst
        · simp [hp, hq]
        · simp [hp, hq]
        · simp [hp, hq, add_comm])
      (fun s t₁ t₂ i j₁ j₂ h₁ h₂ heq => by
        dsimp only [col] at heq; have hp_lt := hidx_lt ⟨s, i⟩
        have h1_lt := hidx_lt ⟨t₁, j₁⟩; have h2_lt := hidx_lt ⟨t₂, j₂⟩
        by_cases hp : idx ⟨s, i⟩ < a
        · simp only [if_pos hp] at heq; have h1ge : a ≤ idx ⟨t₁, j₁⟩ := by
            by_contra hlt; have hs : s = s0 := by
              simpa [eIdx, idxFin] using
                (hpart_iff s0 ⟨idx ⟨s, i⟩, hp_lt⟩).2
                  ⟨by simp [hoff0], by simpa [hoff0] using hp⟩
            have ht : t₁ = s0 := by
              simpa [eIdx, idxFin] using
                (hpart_iff s0 ⟨idx ⟨t₁, j₁⟩, h1_lt⟩).2
                  ⟨by simp [hoff0], by rw [hoff0, zero_add]; exact Nat.lt_of_not_ge hlt⟩
            exact h₁ (hs.trans ht.symm)
          have h2ge : a ≤ idx ⟨t₂, j₂⟩ := by
            by_contra hlt; have hs : s = s0 := by
              simpa [eIdx, idxFin] using
                (hpart_iff s0 ⟨idx ⟨s, i⟩, hp_lt⟩).2
                  ⟨by simp [hoff0], by simpa [hoff0] using hp⟩
            have ht : t₂ = s0 := by
              simpa [eIdx, idxFin] using
                (hpart_iff s0 ⟨idx ⟨t₂, j₂⟩, h2_lt⟩).2
                  ⟨by simp [hoff0], by rw [hoff0, zero_add]; exact Nat.lt_of_not_ge hlt⟩
            exact h₂ (hs.trans ht.symm)
          exact hidx_inj (by omega)
        · simp only [if_neg hp] at heq
          by_cases c1 : idx ⟨t₁, j₁⟩ < a <;> by_cases c2 : idx ⟨t₂, j₂⟩ < a <;>
            simp only [c1, c2, ↓reduceIte] at heq
          · exact hidx_inj (by omega)
          · omega
          · omega
          · exact hidx_inj (by omega)) with ⟨f, hf, hset⟩
    refine h_44 _ hf fun ⟨s, i⟩ => ?_
    rw [hset]; by_cases hs : s = s0
    · subst hs; have hp : idx ⟨s0, i⟩ = i.1 := by simp [idx, hoff0]
      refine h_09
        (2 * (i.1 : ℤ)) (2 * ((i.1 : ℤ) + ((N - a - 1 : ℕ) : ℤ)))
        (fun z hz => by
          rcases hz with ⟨t, hst, j, rfl⟩; have hq_lt := hidx_lt ⟨t, j⟩
          have hq_ge : a ≤ idx ⟨t, j⟩ := by
            by_contra hlt
            have hmem : off s0 ≤ idx ⟨t, j⟩ ∧ idx ⟨t, j⟩ < off s0 + sz s0 :=
              ⟨by simp [hoff0], by rw [hoff0, zero_add]; exact Nat.lt_of_not_ge hlt⟩
            have ht0 : t = s0 := by
              simpa [eIdx, idxFin] using (hpart_iff s0 ⟨idx ⟨t, j⟩, hq_lt⟩).2 hmem
            exact hst ht0.symm
          dsimp only [col]; rw [hp, if_pos i.2]; omega)
        (fun x hlo hhi => by
          let m : ℕ := if x % 2 = 0 then (x / 2).toNat else ((x + 1) / 2).toNat
          have hw_lt : a + (m - i.1) < N := by dsimp [m]; split_ifs <;> omega
          let v := eIdx.symm ⟨a + (m - i.1), hw_lt⟩; have hv_idx : idx v = a + (m - i.1) :=
            congrArg Fin.val (eIdx.apply_symm_apply ⟨a + (m - i.1), hw_lt⟩)
          have hne : s0 ≠ v.1 := fun he => by
            have h1 : a + (m - i.1) < off s0 + sz s0 :=
              ((hpart_iff s0 ⟨a + (m - i.1), hw_lt⟩).1 he.symm).2
            rw [hoff0, zero_add] at h1; omega
          have hmem : 2 * (m : ℤ) ∈
              {z : ℤ | ∃ (t : Fin r) (_ : s0 ≠ t) (j : Fin (sz t)), col s0 t i j = z} := by
            refine ⟨v.1, hne, v.2, ?_⟩
            dsimp only [col]; rw [hp, if_pos i.2, hv_idx]; dsimp [m]; split_ifs <;> omega
          by_cases hpar : x % 2 = 0
          · left; convert hmem using 1; dsimp [m]; rw [if_pos hpar]; omega
          · right; convert hmem using 1; dsimp [m]; rw [if_neg hpar]; omega)
    · have hp_ge : a ≤ idx ⟨s, i⟩ := by
        have := hoff_mono (show s0 < s by
          exact lt_of_le_of_ne (Fin.mk_le_mk.2 (Nat.zero_le _)) (Ne.symm hs))
        dsimp [idx]; omega
      have hp_lt := hidx_lt ⟨s, i⟩; let w : ℕ := idx ⟨s, i⟩ - a
      refine h_09
        (2 * (w : ℤ)) (2 * ((w : ℤ) + ((a - 1 : ℕ) : ℤ)) + 1)
        (fun z hz => by
          rcases hz with ⟨t, _, j, rfl⟩; have hq_lt := hidx_lt ⟨t, j⟩
          dsimp only [col]; rw [if_neg (by omega)]
          split_ifs <;> omega)
        (fun x hlo hhi => by
          let q : ℕ := if x % 2 = 0 then (x / 2).toNat - w else ((x + 1) / 2).toNat - w
          have hq_lt : q < a := by dsimp [q]; split_ifs <;> omega
          have hmem : 2 * ((q : ℤ) + (w : ℤ)) ∈
              {z : ℤ | ∃ (t : Fin r) (_ : s ≠ t) (j : Fin (sz t)), col s t i j = z} := by
            refine ⟨s0, hs, ⟨q, hq_lt⟩, ?_⟩
            dsimp only [col]; have hq0 : idx ⟨s0, ⟨q, hq_lt⟩⟩ = q := by simp [idx, hoff0]
            rw [if_neg (by omega), hq0, if_pos hq_lt]
          by_cases hpar : x % 2 = 0
          · left; convert hmem using 1; dsimp [q]; rw [if_pos hpar]; omega
          · right; convert hmem using 1; dsimp [q]; rw [if_neg hpar]; omega)
  · by_cases heven : N % 2 = 0
    · let M : ℕ := N / 2; have hNM : N = 2 * M := by omega
      have ha_lt_M : a < M := by omega
      have hM2 : 2 ≤ M := by omega
      have hsz_lt : ∀ s : Fin r, sz s < M := fun s => lt_of_le_of_lt (hmax s) ha_lt_M
      let col : ∀ s t : Fin r, Fin (sz s) → Fin (sz t) → ℤ := fun s t i j =>
        let p := idx ⟨s, i⟩; let q := idx ⟨t, j⟩
        if p < M then
          if q < M then 2 * (((p + q) % M : ℕ) : ℤ)
          else 2 * (((p + (q - M)) % M : ℕ) : ℤ) + 1
        else
          if q < M then 2 * (((q + (p - M)) % M : ℕ) : ℤ) + 1
          else 2 * ((((p - M) + (q - M) + 1) % M : ℕ) : ℤ)
      rcases h_23 sz col
        (fun s t i j _ => by
          dsimp only [col]
          by_cases hp : idx ⟨s, i⟩ < M <;> by_cases hq : idx ⟨t, j⟩ < M <;> simp [hp, hq, add_comm])
        (fun s t₁ t₂ i j₁ j₂ _ _ heq => by
          dsimp only [col] at heq; have h1_lt := hidx_lt ⟨t₁, j₁⟩; have h2_lt := hidx_lt ⟨t₂, j₂⟩
          by_cases hp : idx ⟨s, i⟩ < M <;>
            by_cases c1 : idx ⟨t₁, j₁⟩ < M <;> by_cases c2 : idx ⟨t₂, j₂⟩ < M <;>
            simp only [hp, c1, c2, ↓reduceIte] at heq
          · have hm := Fin.mk.inj (h_42 (idx ⟨s, i⟩)
              (b₁ := ⟨idx ⟨t₁, j₁⟩, c1⟩) (b₂ := ⟨idx ⟨t₂, j₂⟩, c2⟩) (by dsimp; omega))
            exact hidx_inj hm
          · omega
          · omega
          · have _ : idx ⟨t₁, j₁⟩ < 2 * M := hNM ▸ hidx_lt ⟨t₁, j₁⟩
            have _ : idx ⟨t₂, j₂⟩ < 2 * M := hNM ▸ hidx_lt ⟨t₂, j₂⟩
            have hm := Fin.mk.inj (h_42 (n := M) (idx ⟨s, i⟩)
              (b₁ := ⟨idx ⟨t₁, j₁⟩ - M, by omega⟩)
              (b₂ := ⟨idx ⟨t₂, j₂⟩ - M, by omega⟩)
              (by dsimp; omega))
            exact hidx_inj (by omega)
          · have hm := Fin.mk.inj (h_42 (idx ⟨s, i⟩ - M)
              (b₁ := ⟨idx ⟨t₁, j₁⟩, c1⟩) (b₂ := ⟨idx ⟨t₂, j₂⟩, c2⟩)
              (by dsimp; rw [add_comm _ (idx ⟨t₁, j₁⟩), add_comm _ (idx ⟨t₂, j₂⟩)]; omega))
            exact hidx_inj hm
          · omega
          · omega
          · have _ : idx ⟨t₁, j₁⟩ < 2 * M := hNM ▸ hidx_lt ⟨t₁, j₁⟩
            have _ : idx ⟨t₂, j₂⟩ < 2 * M := hNM ▸ hidx_lt ⟨t₂, j₂⟩
            have hm := Fin.mk.inj (h_42 (n := M) (idx ⟨s, i⟩ - M + 1)
              (b₁ := ⟨idx ⟨t₁, j₁⟩ - M, by omega⟩)
              (b₂ := ⟨idx ⟨t₂, j₂⟩ - M, by omega⟩)
              (by dsimp
                  rw [show idx ⟨s, i⟩ - M + 1 + (idx ⟨t₁, j₁⟩ - M) =
                        idx ⟨s, i⟩ - M + (idx ⟨t₁, j₁⟩ - M) + 1 by omega,
                      show idx ⟨s, i⟩ - M + 1 + (idx ⟨t₂, j₂⟩ - M) =
                        idx ⟨s, i⟩ - M + (idx ⟨t₂, j₂⟩ - M) + 1 by omega]
                  omega))
            exact hidx_inj (by omega)) with ⟨f, hf, hset⟩
      refine h_44 _ hf fun ⟨s, i⟩ => ?_
      rw [hset]; let A := {z : ℤ | ∃ (t : Fin r) (_ : s ≠ t) (j : Fin (sz t)), col s t i j = z}
      have hmiss_part : ∀ (k : ℕ) (hk : k < N),
          col s (eIdx.symm ⟨k, hk⟩).1 i (eIdx.symm ⟨k, hk⟩).2 ∉ A →
          off s ≤ k ∧ k < off s + sz s := fun k hk hnot => by
        rw [← hpart_iff s ⟨k, hk⟩]; by_contra hne
        exact hnot ⟨(eIdx.symm ⟨k, hk⟩).1, Ne.symm hne, (eIdx.symm ⟨k, hk⟩).2, rfl⟩
      have hcol_k : ∀ (k : ℕ) (hk : k < N),
          idx ⟨(eIdx.symm ⟨k, hk⟩).1, (eIdx.symm ⟨k, hk⟩).2⟩ = k := fun k hk =>
        congrArg Fin.val (eIdx.apply_symm_apply ⟨k, hk⟩)
      have hszs : sz s < M := hsz_lt s; have hp_lt := hidx_lt ⟨s, i⟩
      refine h_09 0 (2 * (M : ℤ) - 1)
        (fun z hz => by
          rcases hz with ⟨t, _, j, rfl⟩; dsimp only [col]
          have : ∀ u : ℕ, u % M < M := fun u => Nat.mod_lt u (by omega)
          split_ifs <;> [have := this (idx ⟨s, i⟩ + idx ⟨t, j⟩);
             have := this (idx ⟨s, i⟩ + (idx ⟨t, j⟩ - M));
             have := this (idx ⟨t, j⟩ + (idx ⟨s, i⟩ - M));
             have := this (idx ⟨s, i⟩ - M + (idx ⟨t, j⟩ - M) + 1)] <;> omega)
        (fun x hlo hhi => by
          by_contra hboth; have hx0 : x ∉ A := fun h => hboth (Or.inl h)
          have hx1 : x + 1 ∉ A := fun h => hboth (Or.inr h)
          by_cases hpar : x % 2 = 0
          · let m : ℕ := (x / 2).toNat
            have hxm : x = 2 * (m : ℤ) := by omega
            have hm : m < M := by omega
            by_cases hp : idx ⟨s, i⟩ < M
            · rcases h_27 (by omega : 0 < M) (idx ⟨s, i⟩) m hm with ⟨w, hw⟩
              have b1 := hmiss_part w.1 (by omega) (by
                dsimp only [col]; rw [if_pos hp, hcol_k, if_pos w.2, hw, ← hxm]; exact hx0)
              have b2 := hmiss_part (M + w.1) (by omega) (by
                dsimp only [col]; rw [if_pos hp, hcol_k, if_neg (by omega),
                  show M + w.1 - M = w.1 by omega, hw, ← hxm]; exact hx1)
              omega
            · rcases h_27 (by omega : 0 < M) (idx ⟨s, i⟩ - M) m hm with ⟨wo, hwo⟩
              rcases h_27 (by omega : 0 < M) (idx ⟨s, i⟩ - M + 1) m hm with ⟨we, hwe⟩
              have b1 := hmiss_part wo.1 (by omega) (by
                dsimp only [col]; rw [if_neg hp, hcol_k, if_pos wo.2,
                  add_comm wo.1, hwo, ← hxm]; exact hx1)
              have b2 := hmiss_part (M + we.1) (by omega) (by
                dsimp only [col]; rw [if_neg hp, hcol_k, if_neg (by omega),
                  show M + we.1 - M = we.1 by omega,
                  show idx ⟨s, i⟩ - M + we.1 + 1 = idx ⟨s, i⟩ - M + 1 + we.1 by omega,
                  hwe, ← hxm]; exact hx0)
              have hrel : wo.1 = (we.1 + 1) % M := by
                have := Fin.mk.inj (h_42 (idx ⟨s, i⟩ - M) (b₁ := wo)
                  (b₂ := ⟨(we.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) (by
                    dsimp; rw [Nat.add_mod (idx ⟨s, i⟩ - M) ((we.1 + 1) % M), Nat.mod_mod,
                      ← Nat.add_mod,
                      show idx ⟨s, i⟩ - M + (we.1 + 1) = idx ⟨s, i⟩ - M + 1 + we.1 by omega,
                      hwo, hwe]))
                exact this
              by_cases hlast : we.1 + 1 < M
              · rw [Nat.mod_eq_of_lt hlast] at hrel; omega
              · have hweM : we.1 + 1 = M := by have := we.2; omega
                rw [hweM, Nat.mod_self] at hrel; omega
          · let m : ℕ := ((x - 1) / 2).toNat
            have hxm : x = 2 * (m : ℤ) + 1 := by omega
            have hm1 : m + 1 < M := by omega
            by_cases hp : idx ⟨s, i⟩ < M
            · rcases h_27 (by omega : 0 < M) (idx ⟨s, i⟩) m (by omega) with ⟨wo, hwo⟩
              rcases h_27 (by omega : 0 < M) (idx ⟨s, i⟩) (m + 1) hm1 with ⟨we, hwe⟩
              have b1 := hmiss_part (M + wo.1) (by omega) (by
                dsimp only [col]; rw [if_pos hp, hcol_k, if_neg (by omega),
                  show M + wo.1 - M = wo.1 by omega, hwo, ← hxm]; exact hx0)
              have b2 := hmiss_part we.1 (by omega) (by
                dsimp only [col]; rw [if_pos hp, hcol_k, if_pos we.2, hwe]
                have he1 : 2 * ((m + 1 : ℕ) : ℤ) = x + 1 := by omega
                rwa [he1])
              have hrel : we.1 = (wo.1 + 1) % M := Fin.mk.inj (h_42 (idx ⟨s, i⟩)
                (b₁ := we) (b₂ := ⟨(wo.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) (by
                  dsimp; have h1M : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
                  rw [Nat.add_mod (idx ⟨s, i⟩) ((wo.1 + 1) % M), Nat.mod_mod, ← Nat.add_mod,
                    ← add_assoc, Nat.add_mod (idx ⟨s, i⟩ + wo.1) 1, hwo, h1M,
                    Nat.mod_eq_of_lt hm1, hwe]))
              by_cases hlast : wo.1 + 1 < M
              · rw [Nat.mod_eq_of_lt hlast] at hrel; omega
              · have hwoM : wo.1 + 1 = M := by have := wo.2; omega
                rw [hwoM, Nat.mod_self] at hrel; omega
            · rcases h_27 (by omega : 0 < M) (idx ⟨s, i⟩ - M) m (by omega) with ⟨w, hw⟩
              have b1 := hmiss_part w.1 (by omega) (by
                dsimp only [col]; rw [if_neg hp, hcol_k, if_pos w.2,
                  add_comm w.1, hw, ← hxm]; exact hx0)
              have hw1 : (idx ⟨s, i⟩ - M + w.1 + 1) % M = m + 1 := by
                have h1M : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
                rw [Nat.add_mod (idx ⟨s, i⟩ - M + w.1) 1, hw, h1M, Nat.mod_eq_of_lt hm1]
              have b2 := hmiss_part (M + w.1) (by omega) (by
                dsimp only [col]; rw [if_neg hp, hcol_k, if_neg (by omega),
                  show M + w.1 - M = w.1 by omega, hw1]
                have he1 : 2 * ((m + 1 : ℕ) : ℤ) = x + 1 := by omega
                rwa [he1])
              omega)
    · let M : ℕ := N / 2; have hNM : N = 2 * M + 1 := by omega
      have hM1 : 1 ≤ M := by omega
      have hsz_le : ∀ s : Fin r, sz s ≤ M := fun s =>
        le_trans (hmax s) (by change a ≤ M; omega)
      have hinv2 : ∀ u : ℕ, 2 * ((M + 1) * u % N) % N = u % N := fun u => by
        rw [Nat.mul_mod_mod, ← mul_assoc, show 2 * (M + 1) = N + 1 by omega,
          add_mul, one_mul, Nat.mul_add_mod_self_left]
      have hinj2 : ∀ x y : ℕ, 2 * x % N = 2 * y % N → x % N = y % N := fun x y h => by
        have hm : (M + 1) * (2 * x % N) % N = (M + 1) * (2 * y % N) % N := by rw [h]
        rwa [Nat.mul_mod_mod, Nat.mul_mod_mod, ← mul_assoc, ← mul_assoc,
          show (M + 1) * 2 = N + 1 by omega, add_mul, add_mul, one_mul, one_mul,
          Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left] at hm
      let col : ∀ s t : Fin r, Fin (sz s) → Fin (sz t) → ℤ := fun s t i j =>
        (((2 * (idx ⟨s, i⟩ + idx ⟨t, j⟩)) % N : ℕ) : ℤ)
      rcases h_23 sz col
        (fun s t i j _ => by dsimp only [col]; rw [add_comm])
        (fun s t₁ t₂ i j₁ j₂ _ _ heq => by
          dsimp only [col] at heq; have h1 := hinj2 _ _ (Int.ofNat.inj heq)
          have h2 := Fin.mk.inj (h_42 (idx ⟨s, i⟩)
            (b₁ := ⟨idx ⟨t₁, j₁⟩, hidx_lt _⟩) (b₂ := ⟨idx ⟨t₂, j₂⟩, hidx_lt _⟩) h1)
          exact hidx_inj h2) with ⟨f, hf, hset⟩
      refine h_44 _ hf fun ⟨s, i⟩ => ?_
      rw [hset]; let A := {z : ℤ | ∃ (t : Fin r) (_ : s ≠ t) (j : Fin (sz t)), col s t i j = z}
      have hszs : sz s ≤ M := hsz_le s; refine h_09 0 ((N : ℤ) - 1)
        (fun z hz => by
          rcases hz with ⟨t, _, j, rfl⟩; dsimp only [col]
          have := Nat.mod_lt (2 * (idx ⟨s, i⟩ + idx ⟨t, j⟩)) (by omega : 0 < N); omega)
        (fun x hlo hhi => by
          by_contra hboth; let c : ℕ := x.toNat; have hxc : x = (c : ℤ) := by omega
          have hc1 : c + 1 < N := by omega
          have hget : ∀ d : ℕ, d < N → (d : ℤ) ∉ A →
              ∃ w : Fin N, (idx ⟨s, i⟩ + w.1) % N = (M + 1) * d % N ∧
                off s ≤ w.1 ∧ w.1 < off s + sz s := fun d hd hnot => by
            rcases h_27 (by omega : 0 < N) (idx ⟨s, i⟩) ((M + 1) * d % N)
              (Nat.mod_lt _ (by omega)) with ⟨w, hw⟩
            refine ⟨w, hw, ?_⟩
            rw [← hpart_iff s w]; by_contra hne
            apply hnot; refine ⟨(eIdx.symm w).1, Ne.symm hne, (eIdx.symm w).2, ?_⟩
            dsimp only [col]; have hwk : idx ⟨(eIdx.symm w).1, (eIdx.symm w).2⟩ = w.1 :=
              congrArg Fin.val (eIdx.apply_symm_apply w)
            have hmulm : 2 * (idx ⟨s, i⟩ + w.1) % N = 2 * ((M + 1) * d % N) % N := by
              rw [Nat.mul_mod, hw, ← Nat.mul_mod, Nat.mul_mod_mod]
            rw [hwk, hmulm, hinv2 d, Nat.mod_eq_of_lt hd]
          rcases hget c (by omega) (fun h => hboth (Or.inl (hxc ▸ h))) with ⟨w₀, hw₀, b₀⟩
          rcases hget (c + 1) hc1 (fun h => hboth (Or.inr (by
            have : x + 1 = ((c + 1 : ℕ) : ℤ) := by omega
            exact this ▸ h))) with ⟨w₁, hw₁, b₁⟩
          have hrel : w₁.1 = (w₀.1 + (M + 1)) % N := Fin.mk.inj (h_42 (idx ⟨s, i⟩)
            (b₁ := w₁) (b₂ := ⟨(w₀.1 + (M + 1)) % N, Nat.mod_lt _ (by omega)⟩) (by
              dsimp
              rw [Nat.add_mod (idx ⟨s, i⟩) ((w₀.1 + (M + 1)) % N), Nat.mod_mod, ← Nat.add_mod,
                ← add_assoc, Nat.add_mod (idx ⟨s, i⟩ + w₀.1), hw₀, ← Nat.add_mod,
                hw₁, mul_add, mul_one]))
          by_cases hwrap : w₀.1 + (M + 1) < N
          · rw [Nat.mod_eq_of_lt hwrap] at hrel; omega
          · have he : (w₀.1 + (M + 1)) % N = w₀.1 + (M + 1) - N := by
              have hsp : w₀.1 + (M + 1) = w₀.1 + (M + 1) - N + N := by omega
              conv_lhs => rw [hsp]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := w₀.2; omega)]
            rw [he] at hrel; omega)
open Finset SimpleGraph in
private lemma h_24 {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) :
    (r = 1 ∨ r % 2 = 0 → localDef (completeMultipartiteGraph (fun _ : Fin r => a)) = 0) ∧
    localDef (completeMultipartiteGraph (fun _ : Fin r => a)) ≤ 1 := by
  classical
  let G := completeMultipartiteGraph (fun _ : Fin r => a)
  by_cases hr1 : r = 1
  · subst hr1; have h0 : localDef G = 0 := by
      refine Nat.eq_zero_of_le_zero
        (h_43 G (f := fun _ => 0) ?_ fun ⟨s, is⟩ => ?_)
      · rw [h_02]; intro ⟨s, _⟩ ⟨t, _⟩ _ h; exact (h (Subsingleton.elim s t)).elim
      · have hemp : incidentColorFinset G (fun _ => 0) ⟨s, is⟩ = ∅ := by
          ext x; simp only [h_40, incidentColors, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
          rintro ⟨⟨t, _⟩, h, _⟩; exact h (Subsingleton.elim s t)
        simp [hemp, finsetLocalDef]
    exact ⟨fun _ => h0, by rw [h0]; omega⟩
  by_cases hev : r % 2 = 0
  · let m := r - 1; have hm : 1 ≤ m ∧ m % 2 = 1 := by omega
    let kap : Fin r → Fin r → ℕ := fun s t =>
      if s.1 = m then (2 * t.1) % m
      else if t.1 = m then (2 * s.1) % m
      else (s.1 + t.1) % m
    have hkap_sym : ∀ s t, kap s t = kap t s := by
      intro s t; dsimp [kap]; split_ifs with h1 h2 h2 <;>
        first | rfl | (rw [h1, h2]) | rw [add_comm]
    have hkap_lt : ∀ s t, kap s t < m := fun s t => by
      dsimp [kap]; split_ifs <;> exact Nat.mod_lt _ (by omega)
    have htwo_mod : ∀ {z : ℕ}, z < m → ¬ 2 * z < m → 2 * z % m = 2 * z - m := by
      intro z hz hge; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have htwo_inj : ∀ {x y : ℕ}, x < m → y < m → (2 * x) % m = (2 * y) % m → x = y := by
      intro x y hx hy h; by_cases b1 : 2 * x < m <;> by_cases b2 : 2 * y < m
      · rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at h; omega
      · rw [Nat.mod_eq_of_lt b1, htwo_mod hy b2] at h; omega
      · rw [htwo_mod hx b1, Nat.mod_eq_of_lt b2] at h; omega
      · rw [htwo_mod hx b1, htwo_mod hy b2] at h; omega
    have hkap_inj : ∀ s t₁ t₂, s ≠ t₁ → s ≠ t₂ → kap s t₁ = kap s t₂ → t₁ = t₂ := by
      intro s t₁ t₂ hn₁ hn₂ h; have hs := s.2; have h1 := t₁.2; have h2 := t₂.2
      dsimp only [kap] at h
      by_cases bs : s.1 = m <;> by_cases b1 : t₁.1 = m <;> by_cases b2 : t₂.1 = m <;>
        simp only [bs, b1, b2, ↓reduceIte] at h
      · exact Fin.ext (b1.trans b2.symm)
      · exact (hn₁ (Fin.ext (bs.trans b1.symm))).elim
      · exact (hn₂ (Fin.ext (bs.trans b2.symm))).elim
      · exact Fin.ext (htwo_inj (by omega) (by omega) h)
      · exact Fin.ext (b1.trans b2.symm)
      · have ht₂ : s.1 = t₂.1 := Fin.mk.inj (h_42 (n := m) s.1
          (b₁ := ⟨s.1, by omega⟩) (b₂ := ⟨t₂.1, by omega⟩) (by simpa [two_mul] using h))
        exact (hn₂ (Fin.ext ht₂)).elim
      · have ht₁ : t₁.1 = s.1 := Fin.mk.inj (h_42 (n := m) s.1
          (b₁ := ⟨t₁.1, by omega⟩) (b₂ := ⟨s.1, by omega⟩) (by simpa [two_mul] using h))
        exact (hn₁ (Fin.ext ht₁.symm)).elim
      · exact Fin.ext (Fin.mk.inj (h_42 (n := m) s.1
          (b₁ := ⟨t₁.1, by omega⟩) (b₂ := ⟨t₂.1, by omega⟩) h))
    let col : ∀ (_ _ : Fin r), Fin a → Fin a → ℤ := fun s t i j =>
      ((kap s t * a + (i.1 + j.1) % a : ℕ) : ℤ)
    rcases h_23 (fun _ : Fin r => a) col
      (fun s t i j _ => by simp [col, hkap_sym s t, add_comm])
      (fun s t₁ t₂ i j₁ j₂ hn₁ hn₂ heq => by
        have hv : kap s t₁ * a + (i.1 + j₁.1) % a = kap s t₂ * a + (i.1 + j₂.1) % a :=
          Int.ofNat.inj heq
        have hr1' := Nat.mod_lt (i.1 + j₁.1) ha; have hr2' := Nat.mod_lt (i.1 + j₂.1) ha
        have hk : kap s t₁ = kap s t₂ := by
          rcases lt_trichotomy (kap s t₁) (kap s t₂) with h | h | h
          · have hle := Nat.mul_le_mul_right a (show kap s t₁ + 1 ≤ kap s t₂ from h)
            rw [add_mul, one_mul] at hle; omega
          · exact h
          · have hle := Nat.mul_le_mul_right a (show kap s t₂ + 1 ≤ kap s t₁ from h)
            rw [add_mul, one_mul] at hle; omega
        have ht : t₁ = t₂ := hkap_inj s t₁ t₂ hn₁ hn₂ hk; subst ht
        have hmod : (i.1 + j₁.1) % a = (i.1 + j₂.1) % a := by
          have : ((kap s t₁ * a + (i.1 + j₁.1) % a : ℕ) : ℤ) =
              ((kap s t₁ * a + (i.1 + j₂.1) % a : ℕ) : ℤ) := heq
          exact Nat.add_left_cancel (Int.ofNat.inj this)
        exact Sigma.ext rfl (heq_of_eq (h_42 i.1 hmod))) with ⟨f, hf, hset⟩
    have h0 : localDef G = 0 := by
      refine Nat.eq_zero_of_le_zero (h_43 G hf fun ⟨s, i⟩ => ?_)
      have hsub : ∀ x ∈ incidentColorFinset G f ⟨s, i⟩, 0 ≤ x ∧ x ≤ ((m * a : ℕ) : ℤ) - 1 := by
        intro x hx; rw [h_40, hset] at hx
        rcases hx with ⟨t, _, j, rfl⟩; have hkl : kap s t + 1 ≤ m := hkap_lt s t
        have hmul : (kap s t + 1) * a ≤ m * a := Nat.mul_le_mul_right a hkl
        have hrm : (i.1 + j.1) % a < a := Nat.mod_lt _ ha; dsimp only [col]
        refine ⟨Int.natCast_nonneg _, ?_⟩
        have hlt : kap s t * a + (i.1 + j.1) % a < m * a := by
          refine lt_of_lt_of_le (show _ < kap s t * a + a from Nat.add_lt_add_left hrm _) ?_
          refine le_of_eq_of_le (show _ = (kap s t + 1) * a from by rw [add_mul, one_mul]) ?_
          exact hmul
        omega
      have hdeg : (incidentColorFinset G f ⟨s, i⟩).card = m * a := by
        rw [card_icf G hf, ← card_neighborFinset_eq_degree]
        have : G.neighborFinset ⟨s, i⟩ =
            Finset.univ.filter (fun q : Σ _ : Fin r, Fin a => s ≠ q.1) := by
          ext q; exact ⟨fun h => mem_filter.2 ⟨mem_univ q, (G.mem_neighborFinset ..).1 h⟩,
            fun h => (G.mem_neighborFinset ..).2 (mem_filter.1 h).2⟩
        rw [this]; have hbij : (Finset.univ.filter (fun q : Σ _ : Fin r, Fin a => s ≠ q.1)).card =
            (Finset.univ.erase s).card * (Finset.univ : Finset (Fin a)).card := by
          rw [← Finset.card_product]; refine Finset.card_bij (fun q _ => (q.1, q.2))
            (fun q hq => Finset.mem_product.2
              ⟨mem_erase.2 ⟨(mem_filter.1 hq).2.symm, mem_univ _⟩,
               mem_univ _⟩)
            (fun q₁ _ q₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
            (fun p hp => ⟨⟨p.1, p.2⟩, mem_filter.2
              ⟨mem_univ _, (mem_erase.1 (Finset.mem_product.1 hp).1).1.symm⟩, rfl⟩)
        rw [hbij, card_erase_of_mem (mem_univ s), card_univ,
          Fintype.card_fin, Finset.card_fin, show r - 1 = m by omega]
      have hle := h_45 hsub (by have : 0 < m * a := Nat.mul_pos (by omega) ha; omega)
      rw [hdeg] at hle; omega
    exact ⟨fun _ => h0, by rw [h0]; omega⟩
  · have hdeg_le : G.maxDegree ≤ (r - 1) * a :=
      maxDegree_le_of_forall_degree_le G _ fun ⟨s, i⟩ => by
        have hsub : G.neighborFinset ⟨s, i⟩ =
            Finset.univ.filter (fun q : Σ _ : Fin r, Fin a => s ≠ q.1) := by
          ext q; exact ⟨fun h => mem_filter.2 ⟨mem_univ q, (G.mem_neighborFinset ..).1 h⟩,
            fun h => (G.mem_neighborFinset ..).2 (mem_filter.1 h).2⟩
        rw [← card_neighborFinset_eq_degree, hsub]
        have hcard : (Finset.univ.filter (fun q : Σ _ : Fin r, Fin a => s ≠ q.1)).card =
            (Finset.univ.erase s).card * (Finset.univ : Finset (Fin a)).card := by
          rw [← Finset.card_product]; exact Finset.card_bij (fun q _ => (q.1, q.2))
            (fun q hq => Finset.mem_product.2
              ⟨mem_erase.2 ⟨(mem_filter.1 hq).2.symm, mem_univ _⟩,
               mem_univ _⟩)
            (fun _ _ _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
            (fun p hp => ⟨⟨p.1, p.2⟩, mem_filter.2
              ⟨mem_univ _, (mem_erase.1 (Finset.mem_product.1 hp).1).1.symm⟩, rfl⟩)
        rw [hcard, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin, Finset.card_fin]
    rcases h_37 G with ⟨c, hc⟩; have hl1 : localDef G ≤ 1 := by
      let f : Sym2 (Σ _ : Fin r, Fin a) → ℤ := fun e => ((c e).1 : ℤ)
      have hf : IsProperEdgeColoring G f := by
        rw [h_02]; intro v u₁ u₂ h₁ h₂ hne heq
        exact hc v u₁ u₂ h₁ h₂ hne (Fin.ext (Int.ofNat.inj heq))
      refine h_43 G hf fun ⟨s, i⟩ => ?_
      have hcard : (incidentColorFinset G f ⟨s, i⟩).card = (r - 1) * a := by
        rw [card_icf G hf, ← card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset ⟨s, i⟩ =
            Finset.univ.filter (fun q : Σ _ : Fin r, Fin a => s ≠ q.1) := by
          ext q; exact ⟨fun h => mem_filter.2 ⟨mem_univ q, (G.mem_neighborFinset ..).1 h⟩,
            fun h => (G.mem_neighborFinset ..).2 (mem_filter.1 h).2⟩
        have hrc : (r - 1) * a =
            ((Finset.univ.erase s) ×ˢ (Finset.univ : Finset (Fin a))).card := by
          rw [Finset.card_product, card_erase_of_mem (mem_univ s), Finset.card_fin, Finset.card_fin]
        rw [hsub, hrc]; exact Finset.card_bij (fun q _ => (q.1, q.2))
          (fun q hq => Finset.mem_product.2
            ⟨mem_erase.2 ⟨(mem_filter.1 hq).2.symm, mem_univ _⟩,
             mem_univ _⟩)
          (fun _ _ _ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
          (fun p hp => ⟨⟨p.1, p.2⟩, mem_filter.2
            ⟨mem_univ _, (mem_erase.1 (Finset.mem_product.1 hp).1).1.symm⟩, rfl⟩)
      have hle := h_45
        (A := incidentColorFinset G f ⟨s, i⟩) (lo := 0) (hi := (G.maxDegree : ℤ))
        (fun x hx => by
          rcases (h_40 G f ⟨s, i⟩ x).1 hx with ⟨u, _, rfl⟩
          exact ⟨Int.natCast_nonneg _, by dsimp only [f]; have := (c s(⟨s, i⟩, u)).2; omega⟩)
        (Int.natCast_nonneg _)
      rw [hcard] at hle; omega
    exact ⟨fun h => (h.elim hr1 hev).elim, hl1⟩

/-- Universal upper bound resolving the weak-local-deficiency half of Problem 6.6 in the negative:
every finite complete multipartite graph `G` has weak local deficiency at most `1` (sharpening
Theorem 3.3 of Casselgren and Petrosyan from `2` to `1`). -/
theorem weakLocalDef_completeMultipartite_le_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsCompleteMultipartite G) : weakLocalDef G ≤ 1 := by
  classical
  cases nonempty_fintype V
  rcases hG with ⟨r, part, hr, hsurj, hadj⟩
  let rawSz : Fin r → ℕ := fun s => (Finset.univ.filter fun v : V => part v = s).card
  have hraw_pos : ∀ s : Fin r, 1 ≤ rawSz s := fun s => by
    rcases hsurj s with ⟨v, rfl⟩
    exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩⟩
  have hsort : ∃ perm : Fin r ≃ Fin r, Antitone (fun s : Fin r => rawSz (perm s)) :=
    ⟨Tuple.sort (fun s : Fin r => OrderDual.toDual (rawSz s)),
     fun _ _ hij => Tuple.monotone_sort (fun s : Fin r => OrderDual.toDual (rawSz s)) hij⟩
  rcases hsort with ⟨perm, hanti⟩
  let sz : Fin r → ℕ := fun s => rawSz (perm s)
  have hpos : ∀ s : Fin r, 1 ≤ sz s := fun s => hraw_pos (perm s)
  have hfiber : ∀ s : Fin r, {v : V // part v = perm s} ≃ Fin (sz s) := fun s =>
    Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype, sz, rawSz])
  let toCmp : V → Σ s : Fin r, Fin (sz s) := fun v =>
    let s := perm.symm (part v)
    ⟨s, hfiber s ⟨v, by simp [s]⟩⟩
  have htoCmp_bij : Function.Bijective toCmp := by
    refine ⟨fun v₁ v₂ h => ?_, fun ⟨s, i⟩ => ?_⟩
    · rcases Sigma.mk.inj_iff.1 h with ⟨hs, hi⟩
      have hs' : perm.symm (part v₁) = perm.symm (part v₂) := hs
      have hp : part v₁ = part v₂ := perm.symm.injective hs'
      have hi' : hfiber (perm.symm (part v₁)) ⟨v₁, by simp⟩ =
          hfiber (perm.symm (part v₁)) ⟨v₂, by simp [hp]⟩ := by
        have hgen : ∀ (s₁ s₂ : Fin r) (h₁ : part v₁ = perm s₁) (h₂ : part v₂ = perm s₂)
            (hs : s₁ = s₂), hfiber s₁ ⟨v₁, h₁⟩ ≍ hfiber s₂ ⟨v₂, h₂⟩ →
            hfiber s₁ ⟨v₁, h₁⟩ = hfiber s₁ ⟨v₂, by rwa [hs]⟩ := by
          rintro s _ h₁ h₂ rfl hh; exact eq_of_heq hh
        exact hgen _ _ _ _ hs' hi
      exact congrArg Subtype.val ((hfiber _).injective hi')
    · let w := (hfiber s).symm i; refine ⟨w.1, ?_⟩
      have hs : perm.symm (part w.1) = s := by rw [w.2, Equiv.symm_apply_apply]
      refine Sigma.ext hs ?_
      have hgen : ∀ (s' : Fin r) (h' : part w.1 = perm s'), s' = s → hfiber s' ⟨w.1, h'⟩ ≍ i := by
        intro s' h' hs'; subst hs'; exact heq_of_eq (by
          have hw : (⟨w.1, h'⟩ : {v : V // part v = perm s'}) = w := Subtype.ext rfl
          rw [hw]; exact (hfiber s').apply_symm_apply i)
      exact hgen _ _ hs
  let iso : G ≃g completeMultipartiteGraph sz :=
    { toEquiv := Equiv.ofBijective toCmp htoCmp_bij
      map_rel_iff' := by
        intro u v
        simp only [Equiv.ofBijective_apply, completeMultipartiteGraph, toCmp, hadj, ne_eq,
          EmbeddingLike.apply_eq_iff_eq] }
  rw [(iso_inv iso).2.2]
  by_cases hr1 : r = 1
  · subst hr1
    exact ((deficiency_hierarchy_and_zero_iff _).1).trans
      (by
        have hsz : sz = fun _ : Fin 1 => sz 0 := funext fun x => congrArg sz (Subsingleton.elim x 0)
        rw [hsz]; exact (h_24 le_rfl (hpos 0)).2)
  exact h_28 sz (by omega) hpos
    (fun s => hanti (Fin.mk_le_mk.2 (Nat.zero_le _)))

/-- Negative resolution of Problem 6.6 (weak local deficiency) of Casselgren and Petrosyan (2026):
there is no finite complete multipartite graph with weak local deficiency `2` (or `>= 2`). -/
theorem problem_6_6_no_completeMultipartite_weakLocalDef_two :
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsCompleteMultipartite G ∧ weakLocalDef G = 2 := by
  rintro ⟨n, G, hG, h2⟩
  have hle := weakLocalDef_completeMultipartite_le_one G hG
  omega

open Finset SimpleGraph in
/-- Exact `{0, 1}` dichotomy for the weak local deficiency of every finite complete multipartite
graph, with `def_wloc(G) = 1` whenever `G` is overfull (odd order and `2 * |E| > (|V| - 1) * Δ`). -/
theorem completeMultipartite_weakLocalDef_dichotomy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsCompleteMultipartite G) :
    (weakLocalDef G = 0 ↔ IsIntervalColorable G) ∧
    (weakLocalDef G = 1 ↔ ¬ IsIntervalColorable G) ∧
    (Odd (Fintype.card V) → (Fintype.card V - 1) * G.maxDegree < 2 * G.edgeFinset.card →
      weakLocalDef G = 1) := by
  classical
  have hle := weakLocalDef_completeMultipartite_le_one G hG
  have hz := (deficiency_hierarchy_and_zero_iff G).2.2.1
  have h1 : weakLocalDef G = 1 ↔ ¬ IsIntervalColorable G :=
    ⟨fun he h => by have := hz.2 h; omega, fun hn => by
      have : weakLocalDef G ≠ 0 := fun h0 => hn (hz.1 h0); omega⟩
  refine ⟨hz, h1, fun hodd hover => h1.2 ?_⟩
  rintro ⟨f, hf, hint⟩
  by_cases hΔ : G.maxDegree = 0
  · rw [hΔ, mul_zero] at hover
    rcases card_pos.1 (by omega : 0 < G.edgeFinset.card) with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.1 he; have hpos : 0 < G.degree u :=
        card_pos.2 ⟨v, (mem_neighborFinset ..).2 huv⟩
      have := G.degree_le_maxDegree u; omega
  · let Δ := G.maxDegree; let g : Sym2 V → Fin Δ := fun e => ⟨((f e).emod (Δ : ℤ)).toNat, by
      have h1 : 0 ≤ (f e).emod (Δ : ℤ) := Int.emod_nonneg _ (by omega)
      have h2 : (f e).emod (Δ : ℤ) < (Δ : ℤ) := Int.emod_lt_of_pos _ (by omega); omega⟩
    have hg : h_01 G Δ g := by
      intro v u₁ u₂ h₁ h₂ hne heq
      set A := incidentColorFinset G f v
      have hc₁ : f s(v, u₁) ∈ A := (h_40 G f v _).2 ⟨u₁, h₁, rfl⟩
      have hc₂ : f s(v, u₂) ∈ A := (h_40 G f v _).2 ⟨u₂, h₂, rfl⟩
      have hne' : A.Nonempty := ⟨_, hc₁⟩; have h0 : finsetLocalDef A = 0 := (h_20 A).2 (by
        have hs : (A : Set ℤ) = incidentColors G f v := by
          ext x; exact h_40 G f v x
        rw [hs]; exact hint v)
      have hcard : A.card ≤ Δ := by
        rw [card_icf G hf]; exact G.degree_le_maxDegree v
      have hspan : A.max' hne' - A.min' hne' < (Δ : ℤ) := by
        rw [finsetLocalDef, dif_pos hne'] at h0; have := A.min'_le _ (A.max'_mem hne'); omega
      have hdiff : |f s(v, u₁) - f s(v, u₂)| < (Δ : ℤ) := by
        have := A.min'_le _ hc₁; have := A.le_max' _ hc₁
        have := A.min'_le _ hc₂; have := A.le_max' _ hc₂; rw [abs_lt]; constructor <;> omega
      have hmod : f s(v, u₁) % (Δ : ℤ) = f s(v, u₂) % (Δ : ℤ) := by
        have hv : (f s(v, u₁) % (Δ : ℤ)).toNat = (f s(v, u₂) % (Δ : ℤ)).toNat :=
          congrArg Fin.val heq
        have hnn1 := Int.emod_nonneg (f s(v, u₁)) (by omega : (Δ : ℤ) ≠ 0)
        have hnn2 := Int.emod_nonneg (f s(v, u₂)) (by omega : (Δ : ℤ) ≠ 0)
        have := congrArg (fun n : ℕ => (n : ℤ)) hv
        rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at this
      have hdvd : ((Δ : ℤ)) ∣ (f s(v, u₁) - f s(v, u₂)) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
      rcases hdvd with ⟨t, ht⟩; have ht0 : t = 0 := by
        by_contra htn; have h1 : (1 : ℤ) ≤ |t| := Int.one_le_abs htn
        have hge : (Δ : ℤ) ≤ |f s(v, u₁) - f s(v, u₂)| := by
          rw [ht, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (Δ : ℤ))]
          exact le_mul_of_one_le_right (by omega) h1
        omega
      have hfeq : f s(v, u₁) = f s(v, u₂) := by rw [ht0, mul_zero] at ht; omega
      exact (h_02 G f).1 hf v u₁ u₂ h₁ h₂ hne hfeq
    have hmatch : ∀ α : Fin Δ, 2 * (G.edgeFinset.filter fun e => g e = α).card ≤
        Fintype.card V - 1 := by
      intro α; let Eα := G.edgeFinset.filter fun e => g e = α
      let Vα := Finset.univ.filter fun v : V => ∃ e ∈ Eα, v ∈ e
      have hinc : 2 * Eα.card = Vα.card := by
        have hsum : ∑ e ∈ Eα, (Finset.univ.filter fun v : V => v ∈ e).card = 2 * Eα.card := by
          have h2 : ∀ e ∈ Eα, (Finset.univ.filter fun v : V => v ∈ e).card = 2 := by
            intro e he
            induction e using Sym2.ind with
            | _ u v =>
              have hne : u ≠ v :=
                G.ne_of_adj (mem_edgeFinset.1 (mem_filter.1 he).1)
              have heq : (Finset.univ.filter fun w : V => w ∈ s(u, v)) = {u, v} := by
                ext w; simp
              rw [heq, card_pair hne]
          rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
        have hswap : ∑ e ∈ Eα, (Finset.univ.filter fun v : V => v ∈ e).card =
            ∑ v ∈ Vα, (Eα.filter fun e => v ∈ e).card := by
          simp_rw [card_filter]
          rw [Finset.sum_comm]
          refine (Finset.sum_subset (Finset.subset_univ Vα) fun v _ hnv => ?_).symm
          refine Finset.sum_eq_zero fun e he => if_neg fun hve => hnv ?_
          exact mem_filter.2 ⟨mem_univ v, e, he, hve⟩
        have h1 : ∀ v ∈ Vα, (Eα.filter fun e => v ∈ e).card = 1 := by
          intro v hv; rcases (mem_filter.1 hv).2 with ⟨e₀, he₀, hve₀⟩
          refine Finset.card_eq_one.2 ⟨e₀, Finset.eq_singleton_iff_unique_mem.2
            ⟨mem_filter.2 ⟨he₀, hve₀⟩, fun e he => ?_⟩⟩
          rcases mem_filter.1 he with ⟨heE, hve⟩
          rcases Sym2.mem_iff_exists.1 hve with ⟨u, rfl⟩
          rcases Sym2.mem_iff_exists.1 hve₀ with ⟨u₀, rfl⟩; by_contra hne
          have hu : u ≠ u₀ := fun h => hne (h ▸ rfl)
          exact hg v u u₀ (mem_edgeFinset.1 (mem_filter.1 heE).1)
            (mem_edgeFinset.1 (mem_filter.1 he₀).1) hu
            ((mem_filter.1 heE).2.trans (mem_filter.1 he₀).2.symm)
        rw [← hsum, hswap, sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
      have hle_V : Vα.card ≤ Fintype.card V := Finset.card_le_univ Vα; rcases hodd with ⟨k, hk⟩
      have hcard_eq : Fintype.card V = 2 * k + 1 := hk; dsimp only [Eα] at hinc; omega
    have htot : ∑ α : Fin Δ, (G.edgeFinset.filter fun e => g e = α).card = G.edgeFinset.card := by
      simp_rw [card_filter]
      rw [Finset.sum_comm]
      simp
    have hsum2 : 2 * G.edgeFinset.card ≤ (Fintype.card V - 1) * Δ := by
      rw [← htot, Finset.mul_sum]
      calc ∑ α : Fin Δ, 2 * (G.edgeFinset.filter fun e => g e = α).card
          ≤ ∑ _ : Fin Δ, (Fintype.card V - 1) := sum_le_sum fun α _ => hmatch α
        _ = (Fintype.card V - 1) * Δ := by simp [sum_const, mul_comm, Δ]
    exact absurd hsum2 (not_le_of_gt hover)

open Finset SimpleGraph in
/-- Companion local-deficiency and deficiency bounds on complete multipartite families for
Problem 6.6: (1) every balanced `K_{a,...,a}` has `def_loc <= 1` (`= 0` if `r = 1` or `r` even);
(2) every split-complete `K_{m, 1, ..., 1}` has `def_loc <= 1`; and (3) every `K_{a, b, 1}` has
`def <= 1` and hence `def_loc <= 1`. -/
theorem completeMultipartite_localDef_le_one_families :
    (∀ r a : ℕ, 1 ≤ r → 1 ≤ a → localDef (completeMultipartiteGraph (fun _ : Fin r => a)) ≤ 1 ∧
      (r = 1 ∨ r % 2 = 0 → localDef (completeMultipartiteGraph (fun _ : Fin r => a)) = 0)) ∧
    (∀ r m : ℕ, 1 ≤ m → localDef (completeMultipartiteGraph
        (fun s : Fin (r + 1) => if s.1 = 0 then m else 1)) ≤ 1) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → deficiency (completeMultipartiteGraph
        (fun i : Fin 3 => if i.1 = 0 then a else if i.1 = 1 then b else 1)) ≤ 1 ∧
      localDef (completeMultipartiteGraph
        (fun i : Fin 3 => if i.1 = 0 then a else if i.1 = 1 then b else 1)) ≤ 1) := by
  classical
  refine ⟨fun r a hr ha => ⟨(h_24 hr ha).2, (h_24 hr ha).1⟩,
    fun r m hm => ?_, fun a b ha hb => ?_⟩
  · let sz : Fin (r + 1) → ℕ := fun s => if s.1 = 0 then m else 1
    let col : ∀ (s t : Fin (r + 1)), Fin (sz s) → Fin (sz t) → ℤ := fun s t i j =>
      if s.1 = 0 then ((t.1 + r + 1 + i.1 : ℕ) : ℤ)
      else if t.1 = 0 then ((s.1 + r + 1 + j.1 : ℕ) : ℤ)
      else ((s.1 + t.1 : ℕ) : ℤ)
    rcases h_23 sz col
      (fun s t i j _ => by dsimp [col]; split_ifs <;> omega)
      (fun s t₁ t₂ i j₁ j₂ hn₁ _ heq => by
        dsimp only [col] at heq
        have h1e : ∀ {t : Fin (r + 1)}, t.1 ≠ 0 → ∀ a b : Fin (sz t), a = b := fun {t} ht a b => by
          have ha : a.1 < if t.1 = 0 then m else 1 := a.2; rw [if_neg ht] at ha
          have hb : b.1 < if t.1 = 0 then m else 1 := b.2; rw [if_neg ht] at hb
          exact Fin.ext (show a.1 = b.1 by omega)
        by_cases bs : s.1 = 0
        · simp only [if_pos bs] at heq
          cases (Fin.ext (by have := Int.ofNat.inj heq; omega) : t₁ = t₂)
          exact Sigma.ext rfl (heq_of_eq (h1e (fun h => hn₁ (Fin.ext (bs.trans h.symm))) j₁ j₂))
        · simp only [if_neg bs] at heq; by_cases b1 : t₁.1 = 0 <;> by_cases b2 : t₂.1 = 0
          · rw [if_pos b1, if_pos b2] at heq
            have hj : j₁.1 = j₂.1 := by have _ := Int.ofNat.inj heq; omega
            have ht : t₁ = t₂ := Fin.ext (b1.trans b2.symm)
            subst ht; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
          · rw [if_pos b1, if_neg b2] at heq; have _ := Int.ofNat.inj heq; have _ := t₂.2; omega
          · rw [if_neg b1, if_pos b2] at heq; have _ := Int.ofNat.inj heq; have _ := t₁.2; omega
          · rw [if_neg b1, if_neg b2] at heq; have _ := Int.ofNat.inj heq
            cases (Fin.ext (by omega) : t₁ = t₂); exact Sigma.ext rfl (heq_of_eq (h1e b1 j₁ j₂)))
      with ⟨f, hf, hset⟩
    refine h_43 _ hf fun ⟨s, i⟩ => ?_
    by_cases hs0 : s.1 = 0
    · by_cases hr0 : r = 0
      · have hemp : incidentColorFinset (completeMultipartiteGraph sz) f ⟨s, i⟩ = ∅ := by
          ext x; rw [h_40, hset]; simp only [Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
          rintro ⟨t, hne, _, _⟩; exact hne (Fin.ext (by omega))
        simp [hemp, finsetLocalDef]
      · have hcard : (incidentColorFinset (completeMultipartiteGraph sz) f ⟨s, i⟩).card = r := by
          rw [card_icf _ hf, ← card_neighborFinset_eq_degree]
          have : (completeMultipartiteGraph sz).neighborFinset ⟨s, i⟩ =
              Finset.univ.image (fun t : Fin r =>
                (⟨⟨t.1 + 1, by omega⟩, ⟨0, by simp [sz]⟩⟩ : Σ u, Fin (sz u))) := by
            ext ⟨u, j⟩
            rw [mem_neighborFinset]; simp only [completeMultipartiteGraph, ne_eq,
              mem_image, mem_univ, true_and]
            constructor
            · intro hne; have hu0 : u.1 ≠ 0 := fun h => hne (Fin.ext (hs0.trans h.symm))
              refine ⟨⟨u.1 - 1, by omega⟩, ?_⟩
              have hue : (⟨u.1 - 1 + 1, by omega⟩ : Fin (r + 1)) = u := Fin.ext (by dsimp; omega)
              have hj0 : j.1 = 0 := by
                have h : j.1 < if u.1 = 0 then m else 1 := j.2; rw [if_neg hu0] at h; omega
              refine Sigma.ext hue ?_
              have hgen : ∀ (u' : Fin (r + 1)) (i' : Fin (sz u')), u' = u → i'.1 = j.1 →
                  i' ≍ j := by rintro _ i' rfl hi; exact heq_of_eq (Fin.ext hi)
              exact hgen _ _ hue hj0.symm
            · rintro ⟨t, he⟩; intro h
              have h1 : t.1 + 1 = u.1 := congrArg Fin.val (Sigma.mk.inj_iff.1 he).1
              have h2 : s.1 = u.1 := congrArg Fin.val h; omega
          rw [this, card_image_of_injective _ (fun t₁ t₂ h => Fin.ext (by
              have := congrArg Fin.val (Sigma.mk.inj_iff.1 h).1; dsimp at this; omega)),
            Finset.card_fin]
        have hle := h_45
          (A := incidentColorFinset (completeMultipartiteGraph sz) f ⟨s, i⟩)
          (lo := ((r + 2 + i.1 : ℕ) : ℤ)) (hi := ((2 * r + 1 + i.1 : ℕ) : ℤ))
          (fun x hx => by
            rw [h_40, hset] at hx; rcases hx with ⟨t, hne, j, rfl⟩
            have ht0 : t.1 ≠ 0 := fun h => hne (Fin.ext (hs0.trans h.symm))
            have := t.2; dsimp [col]; simp only [if_pos hs0]; omega) (by omega)
        rw [hcard] at hle; omega
    · have hcard : (incidentColorFinset (completeMultipartiteGraph sz) f ⟨s, i⟩).card =
          r - 1 + m := by
        rw [card_icf _ hf, ← card_neighborFinset_eq_degree]
        let G := completeMultipartiteGraph sz
        have htot : Fintype.card (Σ u : Fin (r + 1), Fin (sz u)) = m + r := by
          simp [Fintype.card_sigma, Fin.sum_univ_succ, sz]
        have hcompl : (G.neighborFinset ⟨s, i⟩)ᶜ = {⟨s, i⟩} := by
          ext ⟨u, j⟩; rw [mem_compl, mem_neighborFinset]
          simp only [G, completeMultipartiteGraph, ne_eq, not_not, mem_singleton]
          constructor
          · intro he; cases he
            have hi1 : i.1 < if s.1 = 0 then m else 1 := i.2; rw [if_neg hs0] at hi1
            have hj1 : j.1 < if s.1 = 0 then m else 1 := j.2; rw [if_neg hs0] at hj1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (show j.1 = i.1 by omega)))
          · intro he; exact (Sigma.mk.inj_iff.1 he).1.symm
        have hsum := Finset.card_add_card_compl (G.neighborFinset ⟨s, i⟩)
        rw [hcompl, card_singleton, htot] at hsum
        change (G.neighborFinset ⟨s, i⟩).card = r - 1 + m; have _ := s.2; omega
      have hle := h_45
        (A := incidentColorFinset (completeMultipartiteGraph sz) f ⟨s, i⟩)
        (lo := ((s.1 + 1 : ℕ) : ℤ)) (hi := ((s.1 + r + m : ℕ) : ℤ))
        (fun x hx => by
          rw [h_40, hset] at hx; rcases hx with ⟨t, hne, j, rfl⟩
          dsimp only [col]; simp only [if_neg hs0]; by_cases ht0 : t.1 = 0
          · simp only [if_pos ht0]
            have hte : t = 0 := Fin.ext ht0; subst hte; have hj : j.1 < m := by simpa [sz] using j.2
            omega
          · simp only [if_neg ht0]; have := t.2; omega) (by have := s.2; omega)
      rw [hcard] at hle; have := s.2; omega
  · let sz : Fin 3 → ℕ := fun i => if i.1 = 0 then a else if i.1 = 1 then b else 1
    let col : ∀ (s t : Fin 3), Fin (sz s) → Fin (sz t) → ℤ := fun s t i j =>
      match s.1, t.1 with
      | 2, 0 => (j.1 : ℤ)
      | 0, 2 => (i.1 : ℤ)
      | 2, 1 => -((j.1 : ℤ) + 1)
      | 1, 2 => -((i.1 : ℤ) + 1)
      | 1, 0 => if j.1 = 0 then -((i.1 : ℤ) + 2) else (j.1 : ℤ) - ((i.1 : ℤ) + 1)
      | 0, 1 => if i.1 = 0 then -((j.1 : ℤ) + 2) else (i.1 : ℤ) - ((j.1 : ℤ) + 1)
      | _, _ => 0
    rcases h_23 sz col
      (fun s t i j hne => by
        have := s.2; have := t.2; have := Fin.val_ne_of_ne hne
        rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2) with hs | hs | hs <;>
          rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2) with ht | ht | ht <;>
          first | omega | simp [col, hs, ht])
      (fun s t₁ t₂ i j₁ j₂ hn₁ hn₂ heq => by
        rcases s with ⟨sv, hs⟩; rcases t₁ with ⟨u₁, hu₁⟩; rcases t₂ with ⟨u₂, hu₂⟩
        have h1 : sv ≠ u₁ := Fin.val_ne_of_ne hn₁; have h2 : sv ≠ u₂ := Fin.val_ne_of_ne hn₂
        have h1' : j₁.1 < if u₁ = 0 then a else if u₁ = 1 then b else 1 := j₁.2
        have h2' : j₂.1 < if u₂ = 0 then a else if u₂ = 1 then b else 1 := j₂.2
        have hi' : i.1 < if sv = 0 then a else if sv = 1 then b else 1 := i.2
        rcases (by omega : sv = 0 ∨ sv = 1 ∨ sv = 2) with rfl | rfl | rfl <;>
          rcases (by omega : u₁ = 0 ∨ u₁ = 1 ∨ u₁ = 2) with rfl | rfl | rfl <;>
          rcases (by omega : u₂ = 0 ∨ u₂ = 1 ∨ u₂ = 2) with rfl | rfl | rfl <;>
          first
          | omega
          | (dsimp only [col] at heq; simp only [↓reduceIte, Nat.reduceEqDiff] at h1' h2' hi' heq
             have hje : j₁.1 = j₂.1 := by omega
             exact Sigma.ext rfl (heq_of_eq (Fin.ext hje)))
          | (dsimp only [col] at heq; simp only [↓reduceIte, Nat.reduceEqDiff] at h1' h2' hi' heq
             omega))
      with ⟨f, hf, hset⟩
    have hd1 : deficiency (completeMultipartiteGraph sz) ≤ 1 := by
      let v₀ : Σ s : Fin 3, Fin (sz s) := ⟨0, ⟨0, ha⟩⟩; refine h_46 _ hf ?_
      have hcard_deg : ∀ s : Fin 3, ∀ i : Fin (sz s),
          (incidentColorFinset (completeMultipartiteGraph sz) f ⟨s, i⟩).card =
            if s.1 = 0 then b + 1 else if s.1 = 1 then a + 1 else a + b := by
        intro s i; rw [card_icf _ hf, ← card_neighborFinset_eq_degree]
        have htot : Fintype.card (Σ u : Fin 3, Fin (sz u)) = a + b + 1 := by
          simp [Fintype.card_sigma, Fin.sum_univ_three, sz]
        have hcompl : ((completeMultipartiteGraph sz).neighborFinset ⟨s, i⟩)ᶜ =
            Finset.univ.image (fun j : Fin (sz s) => (⟨s, j⟩ : Σ u, Fin (sz u))) := by
          ext ⟨u, j⟩; rw [mem_compl, mem_neighborFinset]
          simp only [completeMultipartiteGraph, ne_eq, mem_image, mem_univ, true_and]
          exact ⟨fun h => by have hs : s = u := of_not_not h; subst hs; exact ⟨j, rfl⟩,
            fun ⟨_, h⟩ => not_not.2 (Sigma.mk.inj_iff.1 h).1⟩
        have hcc : ((completeMultipartiteGraph sz).neighborFinset ⟨s, i⟩)ᶜ.card = sz s := by
          rw [hcompl, card_image_of_injective _ (fun j₁ j₂ h =>
            eq_of_heq (Sigma.mk.inj_iff.1 h).2), Finset.card_fin]
        have hsum := Finset.card_add_card_compl
          ((completeMultipartiteGraph sz).neighborFinset ⟨s, i⟩)
        rw [hcc, htot] at hsum; rcases s with ⟨sv, hs⟩
        rcases (by omega : sv = 0 ∨ sv = 1 ∨ sv = 2) with rfl | rfl | rfl <;>
          simp [sz] at hsum ⊢ <;> omega
      have hzero : ∀ q : Σ s : Fin 3, Fin (sz s), q ≠ v₀ →
          finsetLocalDef (incidentColorFinset (completeMultipartiteGraph sz) f q) = 0 := by
        rintro ⟨⟨sv, hs⟩, i⟩ hne
        rcases (by omega : sv = 0 ∨ sv = 1 ∨ sv = 2) with rfl | rfl | rfl
        · have hi0 : i.1 ≠ 0 := fun h => hne (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
          have hle := h_45
            (A := incidentColorFinset (completeMultipartiteGraph sz) f ⟨⟨0, hs⟩, i⟩)
            (lo := (i.1 : ℤ) - b) (hi := i.1)
            (fun x hx => by
              rw [h_40 (completeMultipartiteGraph sz), hset] at hx
              rcases hx with ⟨⟨tv, ht⟩, hst, j, rfl⟩
              have : tv ≠ 0 := fun h => hst (by subst h; rfl)
              rcases (by omega : tv = 1 ∨ tv = 2) with rfl | rfl
              · have _ : j.1 < b := by simpa [sz] using j.2
                change _ ≤ (if i.1 = 0 then -((j.1 : ℤ) + 2) else (i.1 : ℤ) - (j.1 + 1)) ∧
                  (if i.1 = 0 then -((j.1 : ℤ) + 2) else (i.1 : ℤ) - (j.1 + 1)) ≤ _
                rw [if_neg hi0]; omega
              · change (i.1 : ℤ) - b ≤ i.1 ∧ (i.1 : ℤ) ≤ i.1; omega) (by omega)
          rw [hcard_deg] at hle; simp only [↓reduceIte] at hle; omega
        · have hle := h_45
            (A := incidentColorFinset (completeMultipartiteGraph sz) f ⟨⟨1, hs⟩, i⟩)
            (lo := -((i.1 : ℤ) + 2)) (hi := (a : ℤ) - i.1 - 2) (fun x hx => by
              rw [h_40 (completeMultipartiteGraph sz), hset] at hx
              rcases hx with ⟨⟨tv, ht⟩, hst, j, rfl⟩
              have : tv ≠ 1 := fun h => hst (by subst h; rfl)
              rcases (by omega : tv = 0 ∨ tv = 2) with rfl | rfl
              · have _ : j.1 < a := by simpa [sz] using j.2
                change _ ≤ (if j.1 = 0 then -((i.1 : ℤ) + 2) else (j.1 : ℤ) - (i.1 + 1)) ∧
                  (if j.1 = 0 then -((i.1 : ℤ) + 2) else (j.1 : ℤ) - (i.1 + 1)) ≤ _
                split_ifs <;> omega
              · change -((i.1 : ℤ) + 2) ≤ -(i.1 + 1) ∧ -((i.1 : ℤ) + 1) ≤ _; omega) (by omega)
          rw [hcard_deg] at hle; simp only [one_ne_zero, ↓reduceIte] at hle; omega
        · have hle := h_45
            (A := incidentColorFinset (completeMultipartiteGraph sz) f ⟨⟨2, hs⟩, i⟩)
            (lo := -(b : ℤ)) (hi := (a : ℤ) - 1)
            (fun x hx => by
              rw [h_40 (completeMultipartiteGraph sz), hset] at hx
              rcases hx with ⟨⟨tv, ht⟩, hst, j, rfl⟩
              have : tv ≠ 2 := fun h => hst (by subst h; rfl)
              rcases (by omega : tv = 0 ∨ tv = 1) with rfl | rfl
              · have _ : j.1 < a := j.2; change -(b : ℤ) ≤ j.1 ∧ (j.1 : ℤ) ≤ a - 1; omega
              · have _ : j.1 < b := j.2
                change -(b : ℤ) ≤ -(j.1 + 1) ∧ -((j.1 : ℤ) + 1) ≤ a - 1; omega) (by omega)
          rw [hcard_deg] at hle; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
            ↓reduceIte] at hle; omega
      have hv0 : finsetLocalDef (incidentColorFinset (completeMultipartiteGraph sz) f v₀) ≤ 1 := by
        have hle := h_45
          (A := incidentColorFinset (completeMultipartiteGraph sz) f v₀)
          (lo := -((b : ℤ) + 1)) (hi := 0) (fun x hx => by
            rw [h_40 (completeMultipartiteGraph sz), hset] at hx
            rcases hx with ⟨⟨tv, ht⟩, hst, j, rfl⟩; have : tv ≠ 0 := fun h => hst (by subst h; rfl)
            rcases (by omega : tv = 1 ∨ tv = 2) with rfl | rfl
            · have _ : j.1 < b := j.2; change _ ≤ -((j.1 : ℤ) + 2) ∧ -((j.1 : ℤ) + 2) ≤ 0; omega
            · change -((b : ℤ) + 1) ≤ 0 ∧ (0 : ℤ) ≤ 0; omega) (by omega)
        rw [hcard_deg] at hle; change _ ≤ _ - (b + 1) at hle; omega
      rw [Finset.sum_eq_single v₀ (fun q _ hne => hzero q hne)
        (fun h => absurd (mem_univ v₀) h)]
      exact hv0
    exact ⟨hd1, ((deficiency_hierarchy_and_zero_iff _).2.1).trans hd1⟩

private lemma h_64 (m : ℕ) :
    (4 * m + 1) * (27 ^ m * Nat.choose (4 * m) m) ^ 2 ≤ 2 * (256 ^ m) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : 3 * (k + 1) * (3 * k + 2) * (3 * k + 1) * Nat.choose (4 * (k + 1)) (k + 1) =
        4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.choose (4 * k) k := by
      have h1 : (k + 1) * Nat.choose (4 * k + 4) (k + 1) =
          (4 * k + 4) * Nat.choose (4 * k + 3) k := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (4 * k + 3) k).symm
      have h2 : (3 * k + 3) * Nat.choose (4 * k + 3) k =
          (4 * k + 3) * Nat.choose (4 * k + 2) k := by
        rw [mul_comm]
        simpa [Nat.choose_symm_of_eq_add (show 4 * k + 3 = k + (3 * k + 3) by omega),
          Nat.choose_symm_of_eq_add (show 4 * k + 2 = k + (3 * k + 2) by omega)] using
            (Nat.add_one_mul_choose_eq (4 * k + 2) (3 * k + 2)).symm
      have h3 : (3 * k + 2) * Nat.choose (4 * k + 2) k =
          (4 * k + 2) * Nat.choose (4 * k + 1) k := by
        rw [mul_comm]
        simpa [Nat.choose_symm_of_eq_add (show 4 * k + 2 = k + (3 * k + 2) by omega),
          Nat.choose_symm_of_eq_add (show 4 * k + 1 = k + (3 * k + 1) by omega)] using
            (Nat.add_one_mul_choose_eq (4 * k + 1) (3 * k + 1)).symm
      have h4 : (3 * k + 1) * Nat.choose (4 * k + 1) k = (4 * k + 1) * Nat.choose (4 * k) k := by
        rw [mul_comm]
        simpa [Nat.choose_symm_of_eq_add (show 4 * k + 1 = k + (3 * k + 1) by omega),
          Nat.choose_symm_of_eq_add (show 4 * k = k + 3 * k by omega)] using
            (Nat.add_one_mul_choose_eq (4 * k) (3 * k)).symm
      have hfull : (k + 1) * ((3 * k + 1) * ((3 * k + 2) *
          ((3 * k + 3) * ((k + 1) * Nat.choose (4 * k + 4) (k + 1))))) =
          (k + 1) * (4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
            (k + 1) * Nat.choose (4 * k) k) := by
        refine Eq.trans (show _ = (k + 1) * ((3 * k + 1) * ((3 * k + 2) * ((4 * k + 4) * ((3 * k +
          3) * Nat.choose (4 * k + 3) k)))) from by rw [h1]; ring) ?_
        refine Eq.trans (show _ = (k + 1) * ((3 * k + 1) * ((4 * k + 4) * (4 * k + 3) * ((3 * k +
          2) * Nat.choose (4 * k + 2) k))) from by rw [h2]; ring) ?_
        refine Eq.trans (show _ = (k + 1) * ((4 * k + 4) * (4 * k + 3) * (4 * k + 2) * ((3 * k + 1)
          * Nat.choose (4 * k + 1) k)) from by rw [h3]; ring) ?_
        rw [h4]; ring
      have hc1 : (k + 1) * (3 * (k + 1) * (3 * k + 2) * (3 * k + 1) *
          Nat.choose (4 * (k + 1)) (k + 1)) =
          (k + 1) * (4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * Nat.choose (4 * k) k) := by
        have he : 4 * (k + 1) = 4 * k + 4 := by omega
        rw [he]; have hfull' : (k + 1) * ((k + 1) * (3 * (k + 1) * (3 * k + 2) * (3 * k + 1) *
            (4 * k + 4).choose (k + 1))) =
            (k + 1) * ((k + 1) * (4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
            (4 * k).choose k)) := by
          calc (k + 1) * ((k + 1) * (3 * (k + 1) * (3 * k + 2) * (3 * k + 1) *
                  (4 * k + 4).choose (k + 1)))
              = (k + 1) * ((3 * k + 1) * ((3 * k + 2) *
                  ((3 * k + 3) * ((k + 1) * (4 * k + 4).choose (k + 1))))) := by ring
            _ = (k + 1) * (4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) *
                  (k + 1) * (4 * k).choose k) := hfull
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hfull'
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hc1
    let D := 3 * (k + 1) * (3 * k + 2) * (3 * k + 1)
    let N := 4 * (4 * k + 3) * (4 * k + 2) * (4 * k + 1)
    have hpoly : 729 * (4 * k + 5) * N ^ 2 ≤ 65536 * (4 * k + 1) * D ^ 2 := by
      have hid : 65536 * (4 * k + 1) * D ^ 2 = 729 * (4 * k + 5) * N ^ 2 + 144 * (4 * k + 1) *
            (23040 * k ^ 4 + 48384 * k ^ 3 + 37552 * k ^ 2 + 13040 * k + 1804) := by
        dsimp [D, N]; ring
      omega
    have hDpos : 0 < D ^ 2 :=
      Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    refine Nat.le_of_mul_le_mul_left ?_ hDpos
    calc D ^ 2 * ((4 * (k + 1) + 1) * (27 ^ (k + 1) * Nat.choose (4 * (k + 1)) (k + 1)) ^ 2)
        = 729 * (4 * k + 5) * (27 ^ k) ^ 2 *
            (D * Nat.choose (4 * (k + 1)) (k + 1)) ^ 2 := by ring
      _ = 729 * (4 * k + 5) * N ^ 2 * (27 ^ k * Nat.choose (4 * k) k) ^ 2 := by rw [hstep]; ring
      _ ≤ 65536 * (4 * k + 1) * D ^ 2 * (27 ^ k * Nat.choose (4 * k) k) ^ 2 :=
          Nat.mul_le_mul_right _ hpoly
      _ = 65536 * D ^ 2 * ((4 * k + 1) * (27 ^ k * Nat.choose (4 * k) k) ^ 2) := by ring
      _ ≤ 65536 * D ^ 2 * (2 * (256 ^ k) ^ 2) := Nat.mul_le_mul_left _ ih
      _ = D ^ 2 * (2 * (256 ^ (k + 1)) ^ 2) := by ring
private lemma h_61 (k : ℕ) :
    (27 ^ k) ^ 2 ≤ (6 * k + 1) * (4 ^ k * Nat.choose (3 * k) k) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) * (2 * m + 1) * Nat.choose (3 * (m + 1)) (m + 1) =
        3 * (3 * m + 2) * (3 * m + 1) * Nat.choose (3 * m) m := by
      have h1 : (m + 1) * Nat.choose (3 * m + 3) (m + 1) =
          (3 * m + 3) * Nat.choose (3 * m + 2) m := by
        simpa [mul_comm] using (Nat.add_one_mul_choose_eq (3 * m + 2) m).symm
      have h2 : (2 * m + 2) * Nat.choose (3 * m + 2) m =
          (3 * m + 2) * Nat.choose (3 * m + 1) m := by
        rw [mul_comm]
        simpa [Nat.choose_symm_of_eq_add (show 3 * m + 2 = m + (2 * m + 2) by omega),
          Nat.choose_symm_of_eq_add (show 3 * m + 1 = m + (2 * m + 1) by omega)] using
            (Nat.add_one_mul_choose_eq (3 * m + 1) (2 * m + 1)).symm
      have h3 : (2 * m + 1) * Nat.choose (3 * m + 1) m = (3 * m + 1) * Nat.choose (3 * m) m := by
        rw [mul_comm]
        simpa [Nat.choose_symm_of_eq_add (show 3 * m + 1 = m + (2 * m + 1) by omega),
          Nat.choose_symm_of_eq_add (show 3 * m = m + 2 * m by omega)] using
            (Nat.add_one_mul_choose_eq (3 * m) (2 * m)).symm
      have hfull : (m + 1) * (2 * (m + 1) * (2 * m + 1) * Nat.choose (3 * m + 3) (m + 1)) =
          (m + 1) * (3 * (3 * m + 2) * (3 * m + 1) * Nat.choose (3 * m) m) := by
        refine Eq.trans (show _ = (2 * m + 1) * ((2 * m + 2) * ((m + 1) * Nat.choose (3 * m + 3) (m
          + 1))) from by ring) ?_
        refine Eq.trans (show _ = (2 * m + 1) * ((3 * m + 3) * ((2 * m + 2) * Nat.choose (3 * m +
          2) m)) from by rw [h1]; ring) ?_
        refine Eq.trans (show _ = (3 * m + 3) * (3 * m + 2) * ((2 * m + 1) * Nat.choose (3 * m + 1)
          m) from by rw [h2]; ring) ?_
        rw [h3]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hfull
    let D := 2 * (m + 1) * (2 * m + 1); let N := 3 * (3 * m + 2) * (3 * m + 1)
    have hpoly : 729 * (6 * m + 1) * D ^ 2 ≤ 16 * (6 * m + 7) * N ^ 2 := by
      have hid : 16 * (6 * m + 7) * N ^ 2 = 729 * (6 * m + 1) * D ^ 2 +
          36 * (54 * m ^ 3 + 171 * m ^ 2 + 132 * m + 31) := by
        dsimp [D, N]; ring
      omega
    have hpos : 0 < (6 * m + 1) * D ^ 2 :=
      Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (6 * m + 1) * D ^ 2 * (27 ^ (m + 1)) ^ 2
        = 729 * (6 * m + 1) * D ^ 2 * (27 ^ m) ^ 2 := by ring
      _ ≤ (16 * (6 * m + 7) * N ^ 2) *
            ((6 * m + 1) * (4 ^ m * Nat.choose (3 * m) m) ^ 2) := Nat.mul_le_mul hpoly ih
      _ = (6 * m + 1) * (6 * m + 7) * (4 ^ (m + 1)) ^ 2 *
            (N * Nat.choose (3 * m) m) ^ 2 := by ring
      _ = (6 * m + 1) * D ^ 2 *
            ((6 * (m + 1) + 1) * (4 ^ (m + 1) * Nat.choose (3 * (m + 1)) (m + 1)) ^ 2) := by
          rw [← hstep]; ring
private lemma h_71 {n : ℕ} (hn : 132 ≤ n) :
    (n / 2 + 1) * Nat.choose n (n / 4) * 2 ^ (n + 3 * (n / 4)) <
      Nat.choose n ((n + 2) / 3) ^ 3 := by
  let M := n / 4
  let r4 := n % 4
  have hn4 : n = 4 * M + r4 := by omega
  have hM : 33 ≤ M := by omega
  have hcM : (4 * M + 1) * 27 ^ (2 * M) * Nat.choose n M ^ 2 ≤ 2 * 2 ^ (2 * r4 + 16 * M) := by
    have hsub : ∀ t : ℕ, Nat.choose (4 * M + t) M ≤ 2 ^ t * Nat.choose (4 * M) M := fun t => by
      induction t with
      | zero => simp
      | succ t iht =>
        let m' := M - 1; have hm' : M = m' + 1 := by omega
        have iht' : (4 * (m' + 1) + t).choose (m' + 1) ≤ 2 ^ t * (4 * (m' + 1)).choose (m' + 1) :=
          hm' ▸ iht
        rw [hm', show 4 * (m' + 1) + (t + 1) = (4 * (m' + 1) + t) + 1 by omega,
          Nat.choose_succ_succ]
        have hle : (4 * (m' + 1) + t).choose m' ≤ (4 * (m' + 1) + t).choose (m' + 1) :=
          Nat.choose_le_succ_of_lt_half_left (by omega)
        calc Nat.choose (4 * (m' + 1) + t) m' + Nat.choose (4 * (m' + 1) + t) (m' + 1)
            ≤ 2 * Nat.choose (4 * (m' + 1) + t) (m' + 1) := by omega
          _ ≤ 2 * (2 ^ t * Nat.choose (4 * (m' + 1)) (m' + 1)) := Nat.mul_le_mul_left 2 iht'
          _ = 2 ^ (t + 1) * Nat.choose (4 * (m' + 1)) (m' + 1) := by ring
    have hsq : Nat.choose n M ^ 2 ≤ (2 ^ r4) ^ 2 * Nat.choose (4 * M) M ^ 2 := by
      rw [hn4, ← mul_pow]; exact Nat.pow_le_pow_left (hsub r4) 2
    have h27 : 27 ^ (2 * M) = (27 ^ M) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have h256 : (2 ^ r4) ^ 2 * (2 * (256 ^ M) ^ 2) = 2 * 2 ^ (2 * r4 + 16 * M) := by
      rw [show (256 : ℕ) = 2 ^ 8 by omega, ← pow_mul, ← pow_mul, ← pow_mul, pow_add]
      rw [mul_left_comm (2 ^ (r4 * 2)) 2, show r4 * 2 = 2 * r4 by omega,
        show 8 * (M * 2) = 16 * M by omega]
    calc (4 * M + 1) * 27 ^ (2 * M) * Nat.choose n M ^ 2
        ≤ (4 * M + 1) * (27 ^ M) ^ 2 * ((2 ^ r4) ^ 2 * Nat.choose (4 * M) M ^ 2) := by
          rw [h27]; exact Nat.mul_le_mul_left _ hsq
      _ = (2 ^ r4) ^ 2 * ((4 * M + 1) * (27 ^ M * Nat.choose (4 * M) M) ^ 2) := by ring
      _ ≤ (2 ^ r4) ^ 2 * (2 * (256 ^ M) ^ 2) := Nat.mul_le_mul_left _ (h_64 M)
      _ = 2 * 2 ^ (2 * r4 + 16 * M) := h256
  let s₀ := (n + 2) / 3
  have hcs : 27 ^ (2 * s₀) ≤ 9 * (6 * s₀ + 1) * 2 ^ (4 * s₀) * Nat.choose n s₀ ^ 2 := by
    have habs : ∀ t : ℕ, s₀ ≤ t →
        (t + 1 - s₀) * Nat.choose (t + 1) s₀ = (t + 1) * Nat.choose t s₀ := fun t ht => by
      rw [mul_comm]
      simpa [Nat.choose_symm_of_eq_add (show t + 1 = s₀ + (t + 1 - s₀) by omega),
        Nat.choose_symm_of_eq_add (show t = s₀ + (t - s₀) by omega),
        show t - s₀ + 1 = t + 1 - s₀ by omega] using
        (Nat.add_one_mul_choose_eq t (t - s₀)).symm
    have hcmp : Nat.choose (3 * s₀) s₀ ≤ 3 * Nat.choose n s₀ := by
      rcases (show 3 * s₀ = n ∨ 3 * s₀ = n + 1 ∨ 3 * s₀ = n + 2 by omega) with h | h | h
      · rw [h]; omega
      · have e1 := habs n (by omega); rw [← h, show 3 * s₀ - s₀ = 2 * s₀ by omega] at e1
        have : 2 * s₀ * Nat.choose (3 * s₀) s₀ ≤ 2 * s₀ * (3 * Nat.choose n s₀) := by
          refine le_of_eq_of_le (show _ = 3 * s₀ * Nat.choose n s₀ from e1) ?_
          refine le_of_le_of_eq (show _ ≤ 6 * s₀ * Nat.choose n s₀ from
            Nat.mul_le_mul_right _ (by omega)) ?_
          exact by ring
        exact Nat.le_of_mul_le_mul_left this (by omega)
      · have e1 := habs (n + 1) (by omega)
        have e2 := habs n (by omega); rw [← h, show 3 * s₀ - s₀ = 2 * s₀ by omega] at e1
        rw [show n + 1 - s₀ = 2 * s₀ - 1 by omega] at e2
        have hmul : (2 * s₀ - 1) * (2 * s₀) * Nat.choose (3 * s₀) s₀ =
            (n + 2) * (n + 1) * Nat.choose n s₀ := by
          refine Eq.trans (show _ = (2 * s₀ - 1) * (2 * s₀ * Nat.choose (3 * s₀) s₀) from by ring)
            ?_
          refine Eq.trans (show _ = (n + 2) * ((2 * s₀ - 1) * Nat.choose (n + 1) s₀) from by
            rw [e1, h]; ring) ?_
          rw [e2]; ring
        have hle : (n + 2) * (n + 1) ≤ 3 * ((2 * s₀ - 1) * (2 * s₀)) := by
          refine le_of_le_of_eq (show _ ≤ (2 * (2 * s₀ - 1)) * (3 * s₀) from Nat.mul_le_mul (by
            omega) (by omega)) ?_
          ring
        have hpos : 0 < (2 * s₀ - 1) * (2 * s₀) := Nat.mul_pos (by omega) (by omega)
        refine Nat.le_of_mul_le_mul_left ?_ hpos
        calc (2 * s₀ - 1) * (2 * s₀) * Nat.choose (3 * s₀) s₀
            = (n + 2) * (n + 1) * Nat.choose n s₀ := hmul
          _ ≤ 3 * ((2 * s₀ - 1) * (2 * s₀)) * Nat.choose n s₀ := Nat.mul_le_mul_right _ hle
          _ = (2 * s₀ - 1) * (2 * s₀) * (3 * Nat.choose n s₀) := by ring
    have h27 : 27 ^ (2 * s₀) = (27 ^ s₀) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have h4 : (4 ^ s₀) ^ 2 = 2 ^ (4 * s₀) := by
      rw [show (4 : ℕ) = 2 ^ 2 by omega, ← pow_mul, ← pow_mul]; congr 1; omega
    calc 27 ^ (2 * s₀) = (27 ^ s₀) ^ 2 := h27
      _ ≤ (6 * s₀ + 1) * (4 ^ s₀ * Nat.choose (3 * s₀) s₀) ^ 2 := h_61 s₀
      _ = (6 * s₀ + 1) * (4 ^ s₀) ^ 2 * Nat.choose (3 * s₀) s₀ ^ 2 := by ring
      _ ≤ (6 * s₀ + 1) * (4 ^ s₀) ^ 2 * (3 * Nat.choose n s₀) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcmp 2)
      _ = 9 * (6 * s₀ + 1) * 2 ^ (4 * s₀) * Nat.choose n s₀ ^ 2 := by rw [h4]; ring
  let q := M / 3
  have hq : 11 ≤ q := by omega
  have hind : ∀ t : ℕ, 11 ≤ t → 373248 * (6 * t + 6) * (24 * t + 25) ^ 3 < 25 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => omega
    | succ t ht iht =>
      have h1 : 6 * (t + 1) + 6 ≤ 2 * (6 * t + 6) := by omega
      have h2 : (24 * (t + 1) + 25) ^ 3 ≤ 2 * (24 * t + 25) ^ 3 := by
        have hlin : 4 * (24 * (t + 1) + 25) ≤ 5 * (24 * t + 25) := by omega
        have hc := Nat.pow_le_pow_left hlin 3
        have e1 : (4 * (24 * (t + 1) + 25)) ^ 3 = 64 * (24 * (t + 1) + 25) ^ 3 := by ring
        have e2 : (5 * (24 * t + 25)) ^ 3 = 125 * (24 * t + 25) ^ 3 := by ring
        omega
      have hmul : 373248 * (6 * (t + 1) + 6) * (24 * (t + 1) + 25) ^ 3 ≤
          4 * (373248 * (6 * t + 6) * (24 * t + 25) ^ 3) := by
        refine le_of_le_of_eq (show _ ≤ 373248 * (2 * (6 * t + 6)) * (2 * (24 * t + 25) ^ 3) from
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) ?_
        ring
      calc 373248 * (6 * (t + 1) + 6) * (24 * (t + 1) + 25) ^ 3
          ≤ 4 * (373248 * (6 * t + 6) * (24 * t + 25) ^ 3) := hmul
        _ < 25 * 25 ^ t := by omega
        _ = 25 ^ (t + 1) := by ring
  have hM_bound : 373248 * (n / 2 + 1) * (6 * s₀ + 1) ^ 3 * 2 ^ (46 * M) < 3 ^ (30 * M) := by
    have hnb : 373248 * (n / 2 + 1) * (6 * s₀ + 1) ^ 3 < 25 ^ q := lt_of_le_of_lt
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (show n / 2 + 1 ≤ 6 * q + 6 by omega))
          (Nat.pow_le_pow_left (show 6 * s₀ + 1 ≤ 24 * q + 25 by omega) 3))
        (hind q hq)
    have hbase : 25 * 2 ^ 138 < 3 ^ 90 := by norm_num
    have hrem : 2 ^ 46 ≤ 3 ^ 30 := by norm_num
    have h46 : 2 ^ (46 * M) = (2 ^ 138) ^ q * (2 ^ 46) ^ (M % 3) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    calc 373248 * (n / 2 + 1) * (6 * s₀ + 1) ^ 3 * 2 ^ (46 * M)
        < 25 ^ q * 2 ^ (46 * M) := Nat.mul_lt_mul_of_pos_right hnb
          (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega : 2 ≠ 0)))
      _ = (25 * 2 ^ 138) ^ q * (2 ^ 46) ^ (M % 3) := by rw [h46, mul_pow]; ring
      _ ≤ (3 ^ 90) ^ q * (3 ^ 30) ^ (M % 3) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_lt hbase) q)
            (Nat.pow_le_pow_left hrem (M % 3))
      _ = 3 ^ (30 * M) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have hr4_cmp : 2 ^ (8 * r4 + 8) ≤ 256 * 3 ^ (6 * r4) := by
    rw [pow_add, show 2 ^ (8 * r4) = 256 ^ r4 by
      rw [show (256 : ℕ) = 2 ^ 8 by omega, ← pow_mul],
      show 3 ^ (6 * r4) = 729 ^ r4 by rw [show (729 : ℕ) = 3 ^ 6 by omega, ← pow_mul],
      show (2 ^ 8 : ℕ) = 256 by omega, mul_comm (256 ^ r4) 256]
    exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) r4)
  have hpow_cmp : 1458 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 *
      2 ^ (2 * n + 6 * M + 2 * r4 + 16 * M + 12 * s₀) <
      (4 * M + 1) * 3 ^ (18 * s₀ + 6 * M) := by
    have hexp2 : 2 * n + 6 * M + 2 * r4 + 16 * M + 12 * s₀ ≤ 46 * M + (8 * r4 + 8) := by omega
    have hexp3 : 30 * M + 6 * r4 ≤ 18 * s₀ + 6 * M := by omega
    have hcan : n / 2 + 1 ≤ 4 * M + 1 := by omega
    calc 1458 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 *
            2 ^ (2 * n + 6 * M + 2 * r4 + 16 * M + 12 * s₀)
        ≤ 1458 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 * (2 ^ (46 * M) * 2 ^ (8 * r4 + 8)) := by
          rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp2)
      _ ≤ 1458 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 *
            (2 ^ (46 * M) * (256 * 3 ^ (6 * r4))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr4_cmp)
      _ = (n / 2 + 1) *
            ((373248 * (n / 2 + 1) * (6 * s₀ + 1) ^ 3 * 2 ^ (46 * M)) * 3 ^ (6 * r4)) := by ring
      _ ≤ (4 * M + 1) *
            ((373248 * (n / 2 + 1) * (6 * s₀ + 1) ^ 3 * 2 ^ (46 * M)) * 3 ^ (6 * r4)) :=
          Nat.mul_le_mul_right _ hcan
      _ < (4 * M + 1) * (3 ^ (30 * M) * 3 ^ (6 * r4)) := Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_right hM_bound
              (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega : 3 ≠ 0)))) (by omega)
      _ = (4 * M + 1) * 3 ^ (30 * M + 6 * r4) := by rw [← pow_add]
      _ ≤ (4 * M + 1) * 3 ^ (18 * s₀ + 6 * M) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp3)
  have hsq_lt : ((n / 2 + 1) * Nat.choose n M * 2 ^ (n + 3 * M)) ^ 2 <
      (Nat.choose n s₀ ^ 3) ^ 2 := by
    let K := (4 * M + 1) * 27 ^ (2 * M) * (9 * (6 * s₀ + 1) * 2 ^ (4 * s₀)) ^ 3
    refine Nat.lt_of_mul_lt_mul_left ?_ (a := K)
    have h2pow : (2 ^ (4 * s₀)) ^ 3 * (2 ^ (n + 3 * M)) ^ 2 * 2 ^ (2 * r4 + 16 * M) =
        2 ^ (2 * n + 6 * M + 2 * r4 + 16 * M + 12 * s₀) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have h3pow : 3 ^ (18 * s₀ + 6 * M) = 27 ^ (2 * M) * (27 ^ (2 * s₀)) ^ 3 := by
      rw [show (27 : ℕ) = 3 ^ 3 by omega, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; omega
    calc K * ((n / 2 + 1) * Nat.choose n M * 2 ^ (n + 3 * M)) ^ 2
        = 729 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 * (2 ^ (4 * s₀)) ^ 3 *
            (2 ^ (n + 3 * M)) ^ 2 * ((4 * M + 1) * 27 ^ (2 * M) * Nat.choose n M ^ 2) := by
            dsimp [K]; ring
      _ ≤ 729 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 * (2 ^ (4 * s₀)) ^ 3 *
            (2 ^ (n + 3 * M)) ^ 2 * (2 * 2 ^ (2 * r4 + 16 * M)) :=
            Nat.mul_le_mul_left _ hcM
      _ = 1458 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 *
            ((2 ^ (4 * s₀)) ^ 3 * (2 ^ (n + 3 * M)) ^ 2 * 2 ^ (2 * r4 + 16 * M)) := by ring
      _ = 1458 * (n / 2 + 1) ^ 2 * (6 * s₀ + 1) ^ 3 *
            2 ^ (2 * n + 6 * M + 2 * r4 + 16 * M + 12 * s₀) := by rw [h2pow]
      _ < (4 * M + 1) * 3 ^ (18 * s₀ + 6 * M) := hpow_cmp
      _ = (4 * M + 1) * 27 ^ (2 * M) * (27 ^ (2 * s₀)) ^ 3 := by rw [h3pow]; ring
      _ ≤ (4 * M + 1) * 27 ^ (2 * M) *
            (9 * (6 * s₀ + 1) * 2 ^ (4 * s₀) * Nat.choose n s₀ ^ 2) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcs 3)
      _ = K * (Nat.choose n s₀ ^ 3) ^ 2 := by dsimp [K]; ring
  by_contra hge
  exact absurd hsq_lt (not_lt.2 (Nat.pow_le_pow_left (le_of_not_gt hge) 2))

open Finset in
private lemma h_31 {n : ℕ} (hn : 132 ≤ n) :
    ∃ π : Fin 4 → (Fin n ≃ Fin n),
      ∀ S : Finset (Fin n), (n + 2) / 3 ≤ S.card → S.card ≤ (2 * n) / 3 →
        n / 4 < (Finset.univ.filter fun b : Fin n =>
          (∃ j : Fin 4, (π j).symm b ∈ S) ∧ (∃ j : Fin 4, (π j).symm b ∉ S)).card := by
  classical
  let M := n / 4
  let Perm := Fin n ≃ Fin n
  let Tuple4 := Fin 4 → Perm
  let isMixed : Tuple4 → Finset (Fin n) → Fin n → Prop := fun π S b =>
    (∃ j : Fin 4, (π j).symm b ∈ S) ∧ (∃ j : Fin 4, (π j).symm b ∉ S)
  let badFor : Finset (Fin n) → Finset Tuple4 := fun S =>
    Finset.univ.filter fun π => (Finset.univ.filter (isMixed π S)).card ≤ M
  have hperm_count : ∀ (S B₀ Bmix : Finset (Fin n)), Disjoint B₀ Bmix →
      (Finset.univ.filter fun σ : Perm =>
        (∀ b ∈ B₀, σ.symm b ∈ S) ∧
        (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → σ.symm b ∉ S)).card *
        Nat.choose n S.card ≤ Nat.factorial n * 2 ^ Bmix.card := by
    intro S B₀ Bmix hdisj; let goodP := Finset.univ.filter fun σ : Perm =>
      (∀ b ∈ B₀, σ.symm b ∈ S) ∧ (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → σ.symm b ∉ S)
    have himg : ∀ σ ∈ goodP, Finset.univ.image (fun a : S => σ a.1) =
        B₀ ∪ (Bmix.filter fun b => σ.symm b ∈ S) := by
      intro σ hσ; rcases (mem_filter.1 hσ).2 with ⟨h₁, h₂⟩; ext b
      simp only [mem_image, mem_univ, true_and, Subtype.exists, mem_union, mem_filter]; constructor
      · rintro ⟨a, ha, rfl⟩
        have hbS : σ.symm (σ a) ∈ S := (Equiv.symm_apply_apply σ a).symm ▸ ha
        by_cases hb0 : σ a ∈ B₀
        · exact Or.inl hb0
        · right; refine ⟨?_, hbS⟩; by_contra hbm; exact h₂ (σ a) hb0 hbm hbS
      · rintro (hb0 | ⟨_, hbS⟩)
        · exact ⟨σ.symm b, h₁ b hb0, Equiv.apply_symm_apply σ b⟩
        · exact ⟨σ.symm b, hbS, Equiv.apply_symm_apply σ b⟩
    have hfiber : ∀ T : Finset (Fin n), T.card = S.card →
        (Finset.univ.filter fun σ : Perm => S.image σ = T).card * Nat.choose n S.card =
          Nat.factorial n := by
      intro T hT; have hsame : ∀ T₁ T₂ : Finset (Fin n), T₁.card = S.card → T₂.card = S.card →
          (Finset.univ.filter fun σ : Perm => S.image σ = T₁).card =
            (Finset.univ.filter fun σ : Perm => S.image σ = T₂).card := by
        intro T₁ T₂ h₁ h₂; let eA : T₁ ≃ T₂ := (Fintype.equivFinOfCardEq (by simp [h₁, h₂])).trans
          (Fintype.equivFinOfCardEq rfl).symm
        let eB : (T₁ᶜ : Finset (Fin n)) ≃ (T₂ᶜ : Finset (Fin n)) := Fintype.equivOfCardEq (by
            rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl, h₁, h₂])
        let τ : Perm :=
          { toFun := fun x => if hx : x ∈ T₁ then (eA ⟨x, hx⟩).1
              else (eB ⟨x, mem_compl.2 hx⟩).1
            invFun := fun y => if hy : y ∈ T₂ then (eA.symm ⟨y, hy⟩).1
              else (eB.symm ⟨y, mem_compl.2 hy⟩).1
            left_inv := fun x => by
              by_cases hx : x ∈ T₁
              · have hy : (eA ⟨x, hx⟩).1 ∈ T₂ := (eA ⟨x, hx⟩).2
                simp [hx, hy]
              · have hy : (eB ⟨x, mem_compl.2 hx⟩).1 ∉ T₂ := mem_compl.1 (eB ⟨x, mem_compl.2 hx⟩).2
                simp [hx, hy]
            right_inv := fun y => by
              by_cases hy : y ∈ T₂
              · have hx : (eA.symm ⟨y, hy⟩).1 ∈ T₁ := (eA.symm ⟨y, hy⟩).2
                simp [hy, hx]
              · have hx : (eB.symm ⟨y, mem_compl.2 hy⟩).1 ∉ T₁ :=
                  mem_compl.1 (eB.symm ⟨y, mem_compl.2 hy⟩).2
                simp [hy, hx] }
        have hτ : ∀ x, τ x ∈ T₂ ↔ x ∈ T₁ := fun x => by
          by_cases hx : x ∈ T₁
          · change (if h : x ∈ T₁ then (eA ⟨x, h⟩).1 else (eB ⟨x, mem_compl.2 h⟩).1) ∈ T₂ ↔ _
            rw [dif_pos hx]; exact iff_of_true (eA ⟨x, hx⟩).2 hx
          · change (if h : x ∈ T₁ then (eA ⟨x, h⟩).1 else (eB ⟨x, mem_compl.2 h⟩).1) ∈ T₂ ↔ _
            rw [dif_neg hx]; exact iff_of_false (mem_compl.1 (eB ⟨x, mem_compl.2 hx⟩).2) hx
        refine card_bij (fun σ _ => σ.trans τ) (fun σ hσ => ?_)
          (fun σ₁ _ σ₂ _ h => Equiv.ext fun x => τ.injective (Equiv.congr_fun h x))
          (fun σ hσ => ⟨σ.trans τ.symm, ?_, Equiv.ext fun x => τ.apply_symm_apply (σ x)⟩)
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have he := (mem_filter.1 hσ).2; ext y; rw [mem_image]
          refine ⟨fun ⟨a, ha, hay⟩ => hay ▸ (hτ (σ a)).2 (he ▸ mem_image_of_mem σ ha), fun hy => ?_⟩
          have hx : τ.symm y ∈ T₁ := (hτ (τ.symm y)).1 ((τ.apply_symm_apply y).symm ▸ hy)
          rcases mem_image.1 (he.symm ▸ hx) with ⟨a, ha, hae⟩
          exact ⟨a, ha, (congrArg τ hae).trans (τ.apply_symm_apply y)⟩
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have he := (mem_filter.1 hσ).2; ext x; rw [mem_image]
          refine ⟨fun ⟨a, ha, hax⟩ => hax ▸ (hτ (τ.symm (σ a))).1
            ((τ.apply_symm_apply (σ a)).symm ▸ he ▸ mem_image_of_mem σ ha), fun hx => ?_⟩
          rcases mem_image.1 (he.symm ▸ (hτ x).2 hx) with ⟨a, ha, hae⟩
          exact ⟨a, ha, (congrArg τ.symm hae).trans (τ.symm_apply_apply x)⟩
      let allT := (Finset.univ : Finset (Fin n)).powersetCard S.card
      have hpart : ∑ T₁ ∈ allT, (Finset.univ.filter fun σ : Perm => S.image σ = T₁).card =
          (Finset.univ : Finset Perm).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext σ
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, allT,
            mem_powersetCard, subset_univ]
          exact ⟨fun _ => trivial, fun _ => ⟨S.image σ, card_image_of_injective S σ.injective, rfl⟩⟩
        · intro T₁ _ T₂ _ hne
          exact disjoint_left.2 fun σ h₁ h₂ =>
            hne ((mem_filter.1 h₁).2.symm.trans (mem_filter.1 h₂).2)
      have hconst : ∀ T₁ ∈ allT, (Finset.univ.filter fun σ : Perm => S.image σ = T₁).card =
          (Finset.univ.filter fun σ : Perm => S.image σ = T).card := fun T₁ hT₁ =>
        hsame T₁ T (mem_powersetCard.1 hT₁).2 hT
      rw [sum_congr rfl hconst, sum_const, smul_eq_mul,
        card_powersetCard, card_fin, card_univ, Fintype.card_perm,
        Fintype.card_fin, mul_comm] at hpart
      exact hpart
    let subs := Bmix.powerset.filter fun U => (B₀ ∪ U).card = S.card
    have hsub : goodP ⊆ subs.biUnion fun U =>
        Finset.univ.filter fun σ : Perm => S.image σ = B₀ ∪ U := by
      intro σ hσ; let U := Bmix.filter fun b => σ.symm b ∈ S; have heq : S.image σ = B₀ ∪ U := by
        rw [← himg σ hσ]; ext y; simp
      refine mem_biUnion.2 ⟨U, mem_filter.2
        ⟨mem_powerset.2 (Finset.filter_subset _ _), ?_⟩,
        mem_filter.2 ⟨mem_univ _, heq⟩⟩
      rw [← heq, card_image_of_injective S σ.injective]
    calc goodP.card * Nat.choose n S.card
        ≤ (∑ U ∈ subs, (Finset.univ.filter fun σ : Perm => S.image σ = B₀ ∪ U).card) *
            Nat.choose n S.card :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ U ∈ subs, (Finset.univ.filter fun σ : Perm => S.image σ = B₀ ∪ U).card *
            Nat.choose n S.card := Finset.sum_mul ..
      _ = ∑ _ ∈ subs, Nat.factorial n :=
          sum_congr rfl fun U hU => hfiber (B₀ ∪ U) (mem_filter.1 hU).2
      _ = subs.card * Nat.factorial n := by rw [sum_const, smul_eq_mul]
      _ ≤ Bmix.powerset.card * Nat.factorial n :=
          Nat.mul_le_mul_right _ (card_le_card (Finset.filter_subset _ _))
      _ = Nat.factorial n * 2 ^ Bmix.card := by rw [Finset.card_powerset, mul_comm]
  have hbad_S : ∀ S : Finset (Fin n), S.card = S.card → (badFor S).card * Nat.choose n S.card ^ 4 ≤
        Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 := by
    intro S _; let msets := (Finset.univ : Finset (Fin n)).powersetCard M
    have hcov : badFor S ⊆ msets.biUnion fun Bmix =>
        (Bmixᶜ.powerset).biUnion fun B₀ =>
          Finset.univ.filter fun π : Tuple4 => ∀ j : Fin 4, (∀ b ∈ B₀, (π j).symm b ∈ S) ∧
            (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → (π j).symm b ∉ S) := by
      intro π hπ; let mix0 := Finset.univ.filter (isMixed π S)
      have hle : mix0.card ≤ M := (mem_filter.1 hπ).2
      have hex : ∃ extra ⊆ mix0ᶜ, extra.card = M - mix0.card :=
        Finset.exists_subset_card_eq (by rw [Finset.card_compl, Fintype.card_fin]; omega)
      rcases hex with ⟨extra, hex_sub, hex_c⟩; let Bmix := mix0 ∪ extra
      have hdisj_me : Disjoint mix0 extra :=
        disjoint_left.2 fun x hx he => mem_compl.1 (hex_sub he) hx
      have hBmc : Bmix.card = M := by
        rw [card_union_of_disjoint hdisj_me, hex_c]; omega
      let B₀ := Bmixᶜ.filter fun b => (π 0).symm b ∈ S
      refine mem_biUnion.2 ⟨Bmix, mem_powersetCard.2 ⟨subset_univ _, hBmc⟩,
        mem_biUnion.2 ⟨B₀, mem_powerset.2 (Finset.filter_subset _ _),
          mem_filter.2 ⟨mem_univ _, fun j => ⟨fun b hb => ?_, fun b hb0 hbm => ?_⟩⟩⟩⟩
      · rcases mem_filter.1 hb with ⟨hbm, h0S⟩
        by_contra hjS; have hmx : b ∈ mix0 := mem_filter.2 ⟨mem_univ _, ⟨0, h0S⟩, ⟨j, hjS⟩⟩
        exact mem_compl.1 hbm (mem_union_left extra hmx)
      · have hn0 : (π 0).symm b ∉ S := fun h0S =>
          hb0 (mem_filter.2 ⟨mem_compl.2 hbm, h0S⟩)
        intro hjS; have hmx : b ∈ mix0 := mem_filter.2 ⟨mem_univ _, ⟨j, hjS⟩, ⟨0, hn0⟩⟩
        exact hbm (mem_union_left extra hmx)
    have hinner : ∀ Bmix ∈ msets, ∀ B₀ ∈ Bmixᶜ.powerset,
        (Finset.univ.filter fun π : Tuple4 => ∀ j : Fin 4, (∀ b ∈ B₀, (π j).symm b ∈ S) ∧
          (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → (π j).symm b ∉ S)).card *
          Nat.choose n S.card ^ 4 ≤ (Nat.factorial n * 2 ^ M) ^ 4 := by
      intro Bmix hBm B₀ hB₀; have hBmc : Bmix.card = M := (mem_powersetCard.1 hBm).2
      have hdisj : Disjoint B₀ Bmix := disjoint_left.2 fun x hx hxm =>
        mem_compl.1 (mem_powerset.1 hB₀ hx) hxm
      let gP := Finset.univ.filter fun σ : Perm =>
        (∀ b ∈ B₀, σ.symm b ∈ S) ∧ (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → σ.symm b ∉ S)
      have hcard4 : (Finset.univ.filter fun π : Tuple4 => ∀ j : Fin 4,
          (∀ b ∈ B₀, (π j).symm b ∈ S) ∧
          (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → (π j).symm b ∉ S)).card = gP.card ^ 4 := by
        have hpow : gP.card ^ 4 = Fintype.card (Fin 4 → gP) := by
          rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        rw [hpow, ← Fintype.card_coe]; exact Fintype.card_congr
          { toFun := fun π j => ⟨π.1 j, mem_filter.2
              ⟨mem_univ _, (mem_filter.1 π.2).2 j⟩⟩
            invFun := fun f => ⟨fun j => (f j).1, mem_filter.2
              ⟨mem_univ _, fun j => (mem_filter.1 (f j).2).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard4, ← mul_pow]; exact Nat.pow_le_pow_left (hBmc ▸ hperm_count S B₀ Bmix hdisj) 4
    calc (badFor S).card * Nat.choose n S.card ^ 4
        ≤ (∑ Bmix ∈ msets, ∑ B₀ ∈ Bmixᶜ.powerset, (Finset.univ.filter fun π : Tuple4 => ∀ j : Fin 4,
              (∀ b ∈ B₀, (π j).symm b ∈ S) ∧
              (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → (π j).symm b ∉ S)).card) *
            Nat.choose n S.card ^ 4 := by
          refine Nat.mul_le_mul_right _ ((card_le_card hcov).trans ?_)
          exact Finset.card_biUnion_le.trans
            (sum_le_sum fun _ _ => Finset.card_biUnion_le)
      _ = ∑ Bmix ∈ msets, ∑ B₀ ∈ Bmixᶜ.powerset, (Finset.univ.filter fun π : Tuple4 => ∀ j : Fin 4,
              (∀ b ∈ B₀, (π j).symm b ∈ S) ∧
              (∀ b : Fin n, b ∉ B₀ → b ∉ Bmix → (π j).symm b ∉ S)).card *
              Nat.choose n S.card ^ 4 := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ Bmix ∈ msets, ∑ _ ∈ Bmixᶜ.powerset, (Nat.factorial n * 2 ^ M) ^ 4 :=
          sum_le_sum fun Bmix hBm =>
            sum_le_sum fun B₀ hB₀ => hinner Bmix hBm B₀ hB₀
      _ = Nat.choose n M * 2 ^ (n - M) * (Nat.factorial n * 2 ^ M) ^ 4 := by
          have hc : ∀ Bmix ∈ msets, Bmixᶜ.powerset.card = 2 ^ (n - M) := fun Bmix hBm => by
            rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin,
              (mem_powersetCard.1 hBm).2]
          simp only [sum_const, smul_eq_mul]; rw [sum_congr rfl fun Bmix hBm => by rw [hc Bmix hBm],
            sum_const, smul_eq_mul, card_powersetCard, card_fin, mul_assoc]
      _ = Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 := by
          have : n - M + 4 * M = n + 3 * M := by omega
          rw [mul_pow, ← pow_mul, show M * 4 = 4 * M by omega, show Nat.choose n M * 2 ^ (n - M) *
              (Nat.factorial n ^ 4 * 2 ^ (4 * M)) =
            Nat.choose n M * (2 ^ (n - M) * 2 ^ (4 * M)) * Nat.factorial n ^ 4 by ring,
            ← pow_add, this]
  let sRange := Finset.Icc ((n + 2) / 3) (n / 2)
  let allBad := sRange.biUnion fun s =>
    ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion badFor
  have hlt_all : allBad.card < (Finset.univ : Finset Tuple4).card := by
    have htot : (Finset.univ : Finset Tuple4).card = Nat.factorial n ^ 4 := by
      simp [Tuple4, Perm, Fintype.card_perm]
    rw [htot]; let c₀ := Nat.choose n ((n + 2) / 3)
    have hc₀_pos : 0 < c₀ ^ 3 := Nat.pow_pos (Nat.choose_pos (by omega))
    have hc_ge : ∀ s ∈ sRange, c₀ ≤ Nat.choose n s := by
      intro s hs; rcases mem_Icc.1 hs with ⟨h₁, h₂⟩
      have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n / 2 → Nat.choose n a ≤ Nat.choose n b := by
        intro a b hab hbn
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ b _ ihb =>
          exact (ihb (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
      exact hmono _ s h₁ h₂
    have hper_s : ∀ s ∈ sRange,
        (((Finset.univ : Finset (Fin n)).powersetCard s).biUnion badFor).card * c₀ ^ 3 ≤
          Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 := by
      intro s hs; have hcs_pos : 0 < Nat.choose n s := Nat.choose_pos (by
        have := (mem_Icc.1 hs).2; omega)
      refine Nat.le_of_mul_le_mul_right ?_ hcs_pos
      calc (((Finset.univ : Finset (Fin n)).powersetCard s).biUnion badFor).card *
              c₀ ^ 3 * Nat.choose n s
          ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (badFor S).card) *
              Nat.choose n s ^ 3 * Nat.choose n s :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul Finset.card_biUnion_le
              (Nat.pow_le_pow_left (hc_ge s hs) 3))
        _ = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              (badFor S).card * Nat.choose n s ^ 4 := by
            rw [mul_assoc, ← pow_succ, Finset.sum_mul]
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 :=
            sum_le_sum fun S hS => (mem_powersetCard.1 hS).2 ▸ hbad_S S rfl
        _ = Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 * Nat.choose n s := by
            rw [sum_const, smul_eq_mul, card_powersetCard, card_fin, mul_comm]
    have hfac_pos : 0 < Nat.factorial n ^ 4 := Nat.pow_pos (Nat.factorial_pos n)
    refine Nat.lt_of_mul_lt_mul_right ?_ (a := c₀ ^ 3)
    calc allBad.card * c₀ ^ 3
        ≤ (∑ s ∈ sRange,
            (((Finset.univ : Finset (Fin n)).powersetCard s).biUnion badFor).card) * c₀ ^ 3 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ s ∈ sRange,
            (((Finset.univ : Finset (Fin n)).powersetCard s).biUnion badFor).card * c₀ ^ 3 :=
          Finset.sum_mul ..
      _ ≤ ∑ _ ∈ sRange, Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 := sum_le_sum hper_s
      _ = sRange.card * Nat.choose n M * 2 ^ (n + 3 * M) * Nat.factorial n ^ 4 := by
          rw [sum_const, smul_eq_mul]; ring
      _ ≤ ((n / 2 + 1) * Nat.choose n M * 2 ^ (n + 3 * M)) * Nat.factorial n ^ 4 := by
          have hsr : sRange.card ≤ n / 2 + 1 := by simp [sRange]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsr))
      _ < c₀ ^ 3 * Nat.factorial n ^ 4 :=
          Nat.mul_lt_mul_of_pos_right (h_71 hn) hfac_pos
      _ = Nat.factorial n ^ 4 * c₀ ^ 3 := mul_comm ..
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt_all with ⟨π, _, hnπ⟩
  refine ⟨π, fun S h₁ h₂ => ?_⟩
  by_cases hhalf : S.card ≤ n / 2
  · by_contra hle
    refine hnπ (mem_biUnion.2 ⟨S.card, mem_Icc.2 ⟨h₁, hhalf⟩,
      mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, rfl⟩,
        mem_filter.2 ⟨mem_univ _, le_of_not_gt hle⟩⟩⟩)
  · have hSc₁ : (n + 2) / 3 ≤ Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hSc₂ : Sᶜ.card ≤ n / 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have heq : (Finset.univ.filter (isMixed π Sᶜ)) = (Finset.univ.filter (isMixed π S)) := by
      ext b; simp [isMixed, and_comm]
    by_contra hle
    refine hnπ (mem_biUnion.2 ⟨Sᶜ.card, mem_Icc.2 ⟨hSc₁, hSc₂⟩,
      mem_biUnion.2 ⟨Sᶜ, mem_powersetCard.2 ⟨subset_univ _, rfl⟩,
        mem_filter.2 ⟨mem_univ _, heq.symm ▸ le_of_not_gt hle⟩⟩⟩)
private def h_05 {n : ℕ} (extra : ℕ) (π : Fin 4 → (Fin n ≃ Fin n)) :
    SimpleGraph (Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr (Sum.inl _)) => True
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl ()) => True
    | Sum.inr (Sum.inr (Sum.inl a)), Sum.inr (Sum.inr (Sum.inr b)) => ∃ j : Fin 4, π j a = b
    | Sum.inr (Sum.inr (Sum.inr b)), Sum.inr (Sum.inr (Sum.inl a)) => ∃ j : Fin 4, π j a = b
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr b)) => b.1 = i.1
    | Sum.inr (Sum.inr (Sum.inr b)), Sum.inl i => b.1 = i.1
    | _, _ => False
  symm := ⟨fun x y => by
    rcases x with i | (_ | (a | b)) <;> rcases y with i' | (_ | (a' | b')) <;> simp⟩
  loopless := ⟨fun x => by rcases x with i | (_ | (a | b)) <;> simp⟩
private lemma h_57 {n : ℕ} (extra : ℕ) (π : Fin 4 → (Fin n ≃ Fin n)) :
    (h_05 extra π).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk
    (fun x => match x with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl ()) => 0
      | Sum.inr (Sum.inr (Sum.inl _)) => 1
      | Sum.inr (Sum.inr (Sum.inr _)) => 0)
    (fun {x y} h => by
      rcases x with i | (_ | (a | b)) <;> rcases y with i' | (_ | (a' | b')) <;>
        simp [h_05] at h ⊢)⟩
open SimpleGraph in
private lemma h_56 {n extra : ℕ} (hex : extra ≤ n)
    (π : Fin 4 → (Fin n ≃ Fin n)) :
    (h_05 extra π).Connected := by
  refine { preconnected := fun x y => ?_, nonempty := ⟨Sum.inr (Sum.inl ())⟩ }
  let G := h_05 extra π
  have toB : ∀ b : Fin n, G.Reachable (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr (Sum.inr b))) :=
    fun b =>
      (Adj.reachable (G := G)
        (u := Sum.inr (Sum.inl ())) (v := Sum.inr (Sum.inr (Sum.inl ((π 0).symm b))))
        trivial).trans
        (Adj.reachable ⟨0, Equiv.apply_symm_apply (π 0) b⟩)
  have toApex : ∀ z : Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n, G.Reachable (Sum.inr (Sum.inl ())) z := by
    rintro (i | (_ | (a | b)))
    · exact (toB ⟨i.1, lt_of_lt_of_le i.2 hex⟩).trans
        (Adj.reachable (show (⟨i.1, lt_of_lt_of_le i.2 hex⟩ : Fin n).1 = i.1 from rfl))
    · exact Reachable.refl _
    · exact Adj.reachable trivial
    · exact toB b
  exact (toApex x).symm.trans (toApex y)
open Finset SimpleGraph in
private lemma h_63 {n : ℕ} (extra : ℕ) (π : Fin 4 → (Fin n ≃ Fin n))
    [DecidableRel (h_05 extra π).Adj] :
    (h_05 extra π).degree (Sum.inr (Sum.inl ())) = n ∧
    (∀ i : Fin extra, (h_05 extra π).degree (Sum.inl i) ≤ 1) ∧
    (∀ a : Fin n, (h_05 extra π).degree (Sum.inr (Sum.inr (Sum.inl a))) ≤ 5) ∧
    (∀ b : Fin n, (h_05 extra π).degree (Sum.inr (Sum.inr (Sum.inr b))) ≤
      4 + if b.1 < extra then 1 else 0) := by
  let G := h_05 extra π
  refine ⟨?_, fun i => ?_, fun a => ?_, fun b => ?_⟩
  · rw [← card_neighborFinset_eq_degree]
    have : G.neighborFinset (Sum.inr (Sum.inl ())) = Finset.univ.image (fun a : Fin n =>
          (Sum.inr (Sum.inr (Sum.inl a)) : Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n)) := by
      ext x; rw [mem_neighborFinset]
      rcases x with i | (⟨⟩ | (a | b)) <;> simp [G, h_05]
    rw [this, card_image_of_injective _
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))), Finset.card_fin]
  · rw [← card_neighborFinset_eq_degree]; by_cases hi : i.1 < n
    · have hsub : G.neighborFinset (Sum.inl i) ⊆
          {Sum.inr (Sum.inr (Sum.inr ⟨i.1, hi⟩))} := by
        intro x hx; rw [mem_neighborFinset] at hx
        rcases x with j | (⟨⟩ | (a | b)); exacts [hx.elim, hx.elim, hx.elim,
          mem_singleton.2 (by congr 3; exact Fin.ext (show b.1 = i.1 from hx))]
      exact (card_le_card hsub).trans (by simp)
    · have hemp : G.neighborFinset (Sum.inl i) = ∅ := by
        ext x; rw [mem_neighborFinset]
        rcases x with j | (⟨⟩ | (a | b)) <;> simp [G, h_05]; omega
      rw [hemp]; simp
  · rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (Sum.inr (Sum.inr (Sum.inl a))) ⊆
        insert (Sum.inr (Sum.inl ())) (Finset.univ.image fun j : Fin 4 =>
          (Sum.inr (Sum.inr (Sum.inr (π j a))) : Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n)) := by
      intro x hx; rw [mem_neighborFinset] at hx; rcases x with i | (⟨⟩ | (a' | b))
      · exact hx.elim
      · exact mem_insert_self _ _
      · exact hx.elim
      · rcases hx with ⟨j, rfl⟩
        exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
    exact (card_le_card hsub).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        (card_image_le.trans (by simp)) 1))
  · rw [← card_neighborFinset_eq_degree]
    let base : Finset (Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n) :=
      Finset.univ.image fun j : Fin 4 => Sum.inr (Sum.inr (Sum.inl ((π j).symm b)))
    by_cases hb : b.1 < extra
    · have hsub : G.neighborFinset (Sum.inr (Sum.inr (Sum.inr b))) ⊆
          insert (Sum.inl ⟨b.1, hb⟩) base := by
        intro x hx; rw [mem_neighborFinset] at hx; rcases x with i | (⟨⟩ | (a | b'))
        · exact mem_insert.2 (Or.inl (congrArg Sum.inl (Fin.ext (by
            have he : b.1 = i.1 := hx; exact he.symm))))
        · exact hx.elim
        · rcases hx with ⟨j, rfl⟩
          exact mem_insert_of_mem (mem_image.2
            ⟨j, mem_univ j, by rw [Equiv.symm_apply_apply]⟩)
        · exact hx.elim
      rw [if_pos hb]; exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_image_le.trans (by simp)) 1))
    · have hsub : G.neighborFinset (Sum.inr (Sum.inr (Sum.inr b))) ⊆ base := by
        intro x hx; rw [mem_neighborFinset] at hx; rcases x with i | (⟨⟩ | (a | b'))
        · have he : b.1 = i.1 := hx; exact absurd (he ▸ i.2) hb
        · exact hx.elim
        · rcases hx with ⟨j, rfl⟩
          exact mem_image.2 ⟨j, mem_univ j, by rw [Equiv.symm_apply_apply]⟩
        · exact hx.elim
      rw [if_neg hb, add_zero]
      exact (card_le_card hsub).trans (card_image_le.trans (by simp))

open Finset SimpleGraph in
private lemma h_18 (n extra : ℕ) (hn : 132 ≤ n) (hex : extra ≤ 1) :
    ∃ (G : SimpleGraph (Fin (2 * n + 1 + extra))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = n ∧ n / 132 ≤ weakLocalDef G := by
  classical
  rcases h_31 hn with ⟨π, hexp⟩
  let G₀ := h_05 extra π
  rcases h_63 extra π with ⟨hd0, hdL, hdA, hdB⟩
  have hmax : G₀.maxDegree = n := le_antisymm
    (maxDegree_le_of_forall_degree_le G₀ n fun x => by
      rcases x with i | (⟨⟩ | (a | b))
      · exact (hdL i).trans (by omega)
      · exact hd0.le
      · exact (hdA a).trans (by omega)
      · have hdb := hdB b; split_ifs at hdb <;> exact hdb.trans (by omega))
    (by have h := G₀.degree_le_maxDegree (Sum.inr (Sum.inl ()))
        have he : G₀.degree (Sum.inr (Sum.inl ())) = n := by convert hd0
        omega)
  have hwloc : n / 132 ≤ weakLocalDef G₀ := by
    rcases h_10 G₀ with ⟨f, hf, hfw⟩
    set k := weakLocalDef G₀
    let apex : Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n := Sum.inr (Sum.inl ())
    let inA : Fin n → Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n := fun a => Sum.inr (Sum.inr (Sum.inl a))
    let inB : Fin n → Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n := fun b => Sum.inr (Sum.inr (Sum.inr b))
    let g : Fin n → ℤ := fun a => f s(apex, inA a); have hginj : Function.Injective g := by
      intro a₁ a₂ heq; by_contra hne
      exact (h_02 G₀ f).1 hf apex (inA a₁) (inA a₂) trivial trivial
        (fun h => hne (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))) heq
    have hspan_v : ∀ (v u₁ u₂ : Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n), G₀.Adj v u₁ → G₀.Adj v u₂ →
        f s(v, u₂) - f s(v, u₁) ≤ ((k : ℤ) + 1) * ((G₀.degree v : ℤ) - 1) := by
      intro v u₁ u₂ h₁ h₂
      have hset : (incidentColorFinset G₀ f v : Set ℤ) = incidentColors G₀ f v := by
        ext c; exact h_40 G₀ f v c
      have hs := h_07 (hset.symm ▸ hfw v)
        ((h_40 G₀ f v _).2 ⟨u₁, h₁, rfl⟩)
        ((h_40 G₀ f v _).2 ⟨u₂, h₂, rfl⟩)
      rwa [card_icf G₀ hf v] at hs
    let bWt : Fin n → ℕ := fun b => 11 + if b.1 < extra then 1 else 0
    have hBspan : ∀ (b : Fin n) (j₁ j₂ : Fin 4),
        g ((π j₂).symm b) - g ((π j₁).symm b) ≤ (bWt b : ℤ) * ((k : ℤ) + 1) := by
      intro b j₁ j₂; let a₁ := (π j₁).symm b; let a₂ := (π j₂).symm b
      have ha₁b : G₀.Adj (inA a₁) (inB b) := ⟨j₁, Equiv.apply_symm_apply (π j₁) b⟩
      have ha₂b : G₀.Adj (inA a₂) (inB b) := ⟨j₂, Equiv.apply_symm_apply (π j₂) b⟩
      have s1 := hspan_v (inA a₁) apex (inB b) trivial ha₁b
      have s2 := hspan_v (inB b) (inA a₁) (inA a₂) ha₁b.symm ha₂b.symm
      have s3 := hspan_v (inA a₂) (inB b) apex ha₂b trivial
      have d1 : (G₀.degree (inA a₁) : ℤ) - 1 ≤ 4 := by
        have : G₀.degree (inA a₁) ≤ 5 := hdA a₁; omega
      have d2 : (G₀.degree (inB b) : ℤ) - 1 ≤ ((3 + if b.1 < extra then 1 else 0 : ℕ) : ℤ) := by
        have : G₀.degree (inB b) ≤ 4 + if b.1 < extra then 1 else 0 := hdB b; omega
      have d3 : (G₀.degree (inA a₂) : ℤ) - 1 ≤ 4 := by
        have : G₀.degree (inA a₂) ≤ 5 := hdA a₂; omega
      have hbW : (bWt b : ℤ) = 8 + ((3 + if b.1 < extra then 1 else 0 : ℕ) : ℤ) := by
        dsimp [bWt]; split_ifs <;> omega
      have m1 : ((k : ℤ) + 1) * ((G₀.degree (inA a₁) : ℤ) - 1) ≤
          4 * ((k : ℤ) + 1) := by
        rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left d1 (by omega)
      have m2 : ((k : ℤ) + 1) * ((G₀.degree (inB b) : ℤ) - 1) ≤
          ((3 + if b.1 < extra then 1 else 0 : ℕ) : ℤ) * ((k : ℤ) + 1) := by
        rw [mul_comm _ ((k : ℤ) + 1)]; exact mul_le_mul_of_nonneg_left d2 (by omega)
      have m3 : ((k : ℤ) + 1) * ((G₀.degree (inA a₂) : ℤ) - 1) ≤
          4 * ((k : ℤ) + 1) := by
        rw [mul_comm 4]; exact mul_le_mul_of_nonneg_left d3 (by omega)
      have hga₁ : g a₁ = f s(inA a₁, apex) := congrArg f Sym2.eq_swap
      have hga₂ : g a₂ = f s(inA a₂, apex) := congrArg f Sym2.eq_swap
      have hba₁ : f s(inB b, inA a₁) = f s(inA a₁, inB b) := congrArg f Sym2.eq_swap
      have hba₂ : f s(inB b, inA a₂) = f s(inA a₂, inB b) := congrArg f Sym2.eq_swap
      have hm2' : ((3 + if b.1 < extra then 1 else 0 : ℕ) : ℤ) * ((k : ℤ) + 1) =
          ((bWt b : ℤ) - 8) * ((k : ℤ) + 1) := by rw [hbW]; ring
      have hmul_b : ((bWt b : ℤ) - 8) * ((k : ℤ) + 1) + 8 * ((k : ℤ) + 1) =
          (bWt b : ℤ) * ((k : ℤ) + 1) := by ring
      linarith [s1, s2, s3, m1, m2, m3, hm2', hmul_b, hga₁, hga₂, hba₁, hba₂]
    let perm : Fin n ≃ Fin n := Tuple.sort g; have hmono : StrictMono (g ∘ perm) :=
      (Tuple.monotone_sort g).strictMono_of_injective (hginj.comp perm.injective)
    let i₁ : Fin n := ⟨(n + 2) / 3 - 1, by omega⟩; let i₂ : Fin n := ⟨(2 * n) / 3, by omega⟩
    let t₁ : ℤ := g (perm i₁); let t₂ : ℤ := g (perm i₂)
    have hgap : (i₂.1 : ℤ) - (i₁.1 : ℤ) ≤ t₂ - t₁ := by
      have hind : ∀ d : ℕ, (hd : i₁.1 + d < n) →
          (d : ℤ) ≤ g (perm ⟨i₁.1 + d, hd⟩) - g (perm i₁) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd; have h1 := ihd (by omega)
          have h2 : g (perm ⟨i₁.1 + d, by omega⟩) < g (perm ⟨i₁.1 + (d + 1), hd⟩) :=
            hmono (Fin.mk_lt_mk.2 (by omega))
          omega
      have := hind (i₂.1 - i₁.1) (by dsimp [i₁, i₂]; omega)
      have heq : (⟨i₁.1 + (i₂.1 - i₁.1), by dsimp [i₁, i₂]; omega⟩ : Fin n) = i₂ :=
        Fin.ext (by dsimp [i₁, i₂]; omega)
      rw [heq] at this; have hle_i : i₁.1 ≤ i₂.1 := by dsimp [i₁, i₂]; omega
      omega
    let Tset := Finset.Ico t₁ t₂
    let St : ℤ → Finset (Fin n) := fun t => univ.filter fun a => g a ≤ t
    have hSt_card : ∀ t ∈ Tset, (n + 2) / 3 ≤ (St t).card ∧ (St t).card ≤ (2 * n) / 3 := by
      intro t ht; rcases mem_Ico.1 ht with ⟨ht₁, ht₂⟩; constructor
      · have hsub : (univ.filter fun i : Fin n => i.1 ≤ i₁.1).image perm ⊆ St t := by
          intro a ha; rcases mem_image.1 ha with ⟨i, hi, rfl⟩; exact mem_filter.2 ⟨mem_univ _,
            ((Tuple.monotone_sort g) (Fin.mk_le_mk.2 (mem_filter.1 hi).2)).trans ht₁⟩
        have hc : (univ.filter fun i : Fin n => i.1 ≤ i₁.1).card = i₁.1 + 1 := by
          have : (univ.filter fun i : Fin n => i.1 ≤ i₁.1) = univ.image
              (fun m : Fin (i₁.1 + 1) => (⟨m.1, by dsimp [i₁] at m; omega⟩ : Fin n)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
            refine ⟨fun h => ⟨⟨i.1, by omega⟩, rfl⟩, fun ⟨m, hm⟩ => ?_⟩
            have := m.2; cases hm; dsimp; omega
          rw [this, card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)), card_fin]
        have hle := card_le_card hsub; rw [card_image_of_injective _ perm.injective, hc] at hle
        dsimp [i₁] at hle; omega
      · have hsub : St t ⊆ (univ.filter fun i : Fin n => i.1 < i₂.1).image perm := by
          intro a ha; refine mem_image.2 ⟨perm.symm a, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
          by_contra hge; have hle_g : t₂ ≤ g a := by
            have := (Tuple.monotone_sort g) (a := i₂) (b := perm.symm a)
              (Fin.mk_le_mk.2 (Nat.le_of_not_lt hge))
            change g (perm i₂) ≤ g (perm (perm.symm a)) at this
            rwa [Equiv.apply_symm_apply] at this
          have := (mem_filter.1 ha).2; omega
        have hc : (univ.filter fun i : Fin n => i.1 < i₂.1).card = i₂.1 := by
          have : (univ.filter fun i : Fin n => i.1 < i₂.1) = univ.image
              (fun m : Fin i₂.1 => (⟨m.1, by dsimp [i₂] at m; omega⟩ : Fin n)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_image]
            exact ⟨fun h => ⟨⟨i.1, h⟩, rfl⟩, fun ⟨m, hm⟩ => by subst hm; exact m.2⟩
          rw [this, card_image_of_injective _ (fun _ _ h => Fin.ext (Fin.mk.inj h)), card_fin]
        have hle := card_le_card hsub; rw [card_image_of_injective _ perm.injective, hc] at hle
        exact hle
    let crosses : ℤ → Fin n → Prop := fun t b =>
      (∃ j : Fin 4, (π j).symm b ∈ St t) ∧ (∃ j : Fin 4, (π j).symm b ∉ St t)
    have hper_b : ∀ b : Fin n, (Tset.filter fun t => crosses t b).card ≤ bWt b * (k + 1) := by
      intro b; let vals : Finset ℤ := univ.image fun j : Fin 4 => g ((π j).symm b)
      have hvne : vals.Nonempty := ⟨g ((π 0).symm b), mem_image_of_mem _ (mem_univ 0)⟩
      let lo := vals.min' hvne; let hi := vals.max' hvne
      have hsub : Tset.filter (fun t => crosses t b) ⊆ Finset.Ico lo hi := by
        intro t ht; rcases (mem_filter.1 ht).2 with ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
        have h1 : g ((π j₁).symm b) ≤ t := (mem_filter.1 hj₁).2
        have h2 : t < g ((π j₂).symm b) := lt_of_not_ge fun h =>
          hj₂ (mem_filter.2 ⟨mem_univ _, h⟩)
        exact mem_Ico.2
          ⟨(vals.min'_le _ (mem_image_of_mem _ (mem_univ j₁))).trans h1,
           lt_of_lt_of_le h2 (vals.le_max' _ (mem_image_of_mem _ (mem_univ j₂)))⟩
      rcases mem_image.1 (vals.min'_mem hvne) with ⟨j₁, _, hj₁⟩
      rcases mem_image.1 (vals.max'_mem hvne) with ⟨j₂, _, hj₂⟩
      have hsp : hi - lo ≤ (bWt b : ℤ) * ((k : ℤ) + 1) := by
        dsimp [lo, hi]; rw [← hj₁, ← hj₂]; exact hBspan b j₁ j₂
      have hc := card_le_card hsub; rw [Int.card_Ico] at hc; have hhi : lo ≤ hi := by
        dsimp [lo, hi]; rw [← hj₂]; exact vals.min'_le _ (mem_image_of_mem _ (mem_univ j₂))
      have h2 : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
      have h3 : (hi - lo).toNat ≤ bWt b * (k + 1) :=
        Int.ofNat_le.1 (by rw [h2]; push_cast; omega)
      exact hc.trans h3
    have hsum_wt : (∑ b : Fin n, bWt b) ≤ 11 * n + 1 := by
      have h1 : (∑ b : Fin n, bWt b) =
          11 * n + (univ.filter fun b : Fin n => b.1 < extra).card := by
        simp only [bWt, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_boole, Nat.cast_id]
        ring
      have h2 : (univ.filter fun b : Fin n => b.1 < extra).card ≤ 1 := by
        have hsub : (univ.filter fun b : Fin n => b.1 < extra) ⊆ {⟨0, by omega⟩} := by
          intro b hb; have : b.1 < extra := (mem_filter.1 hb).2
          exact mem_singleton.2 (Fin.ext (by dsimp; omega))
        exact (card_le_card hsub).trans (by simp)
      omega
    have hcoarea : Tset.card * (n / 4 + 1) ≤ (11 * n + 1) * (k + 1) := by
      calc Tset.card * (n / 4 + 1)
          = ∑ _ ∈ Tset, (n / 4 + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ Tset, (univ.filter fun b : Fin n => crosses t b).card :=
            sum_le_sum fun t ht => hexp (St t) (hSt_card t ht).1 (hSt_card t ht).2
        _ = ∑ b : Fin n, (Tset.filter fun t => crosses t b).card := by
            simp_rw [card_filter]; exact Finset.sum_comm
        _ ≤ ∑ b : Fin n, bWt b * (k + 1) := sum_le_sum fun b _ => hper_b b
        _ = (∑ b : Fin n, bWt b) * (k + 1) := (Finset.sum_mul ..).symm
        _ ≤ (11 * n + 1) * (k + 1) := Nat.mul_le_mul_right _ hsum_wt
    have h4 : n + 1 ≤ 4 * (n / 4 + 1) := by omega
    by_contra hlt
    have hkle : 132 * (k + 1) ≤ n := by omega
    have h12 : 12 * (Tset.card * (n / 4 + 1)) ≤ 12 * ((11 * n + 1) * (k + 1)) :=
      Nat.mul_le_mul_left 12 hcoarea
    by_cases heq_n : 132 * (k + 1) = n
    · have h3 : n + 3 ≤ 3 * Tset.card := by
        rw [Int.card_Ico]; dsimp [i₁, i₂] at hgap; omega
      have hmul : (n + 3) * (n + 1) ≤ 12 * (Tset.card * (n / 4 + 1)) :=
        (Nat.mul_le_mul h3 h4).trans (le_of_eq (by ring))
      have hr : 12 * ((11 * n + 1) * (k + 1)) = (11 * n + 1) * (12 * (k + 1)) := by ring
      have hl : (11 * n + 1) * (12 * (k + 1)) < (n + 3) * (n + 1) := by
        have := Nat.mul_le_mul_left 11 hkle
        have e1 : 12 * ((11 * n + 1) * (k + 1)) = n * (132 * (k + 1)) + 12 * (k + 1) := by ring
        rw [← hr, e1, heq_n]; have e2 : (n + 3) * (n + 1) = n * n + 4 * n + 3 := by ring
        rw [e2]; omega
      omega
    · have hkle' : 132 * (k + 1) + 1 ≤ n := by omega
      have h3 : n ≤ 3 * Tset.card + 1 := by
        rw [Int.card_Ico]; dsimp [i₁, i₂] at hgap; omega
      have hmul : n * (n + 1) ≤ 12 * (Tset.card * (n / 4 + 1)) + 4 * (n / 4 + 1) :=
        (Nat.mul_le_mul h3 h4).trans (le_of_eq (by ring))
      have h1 : 12 * ((11 * n + 1) * (k + 1)) ≤ n * (n - 1) + 12 * (k + 1) := by
        have e1 : 12 * ((11 * n + 1) * (k + 1)) = n * (132 * (k + 1)) + 12 * (k + 1) := by ring
        rw [e1]; exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) _
      have e2 : n * (n + 1) = n * (n - 1) + 2 * n := by
        rcases n with _ | t
        · omega
        simp only [Nat.add_sub_cancel]; ring
      omega
  let eV : (Fin extra ⊕ Unit ⊕ Fin n ⊕ Fin n) ≃ Fin (2 * n + 1 + extra) :=
    Fintype.equivFinOfCardEq (by simp; omega)
  let G : SimpleGraph (Fin (2 * n + 1 + extra)) := G₀.map eV.toEmbedding
  have iso : G₀ ≃g G := SimpleGraph.Iso.map eV G₀
  refine ⟨G, inferInstance, iso.connected_iff.1 (h_56 (by omega) π), ?_, ?_, ?_⟩
  · rcases h_57 extra π with ⟨col⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => col (iso.symm v))
      (fun h => col.valid (iso.symm.map_rel_iff.2 h))⟩
  · refine (le_antisymm
      (maxDegree_le_of_forall_degree_le G G₀.maxDegree fun v => by
        rw [← iso.symm.degree_eq v]; exact G₀.degree_le_maxDegree _)
      (maxDegree_le_of_forall_degree_le G₀ G.maxDegree fun u => by
        rw [← iso.degree_eq u]; exact G.degree_le_maxDegree _)).trans hmax
  · rwa [← (iso_inv iso).2.2]

/-- Existence of connected simple bipartite Pinsker expander-apex graphs with weak local deficiency
growing linearly in both maximum degree and order: for every `n >= 132`, there exists a connected
simple bipartite graph `G` on `Fin (2 * n + 1)` with `Delta(G) = n` and
`def_wloc(G) >= n / 132`. -/
theorem pinsker_bipartite_expander_apex (n : ℕ) (hn : 132 ≤ n) :
    ∃ (G : SimpleGraph (Fin (2 * n + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = n ∧ n / 132 ≤ weakLocalDef G :=
  h_18 n 0 hn (Nat.zero_le 1)

/-- **Problem 6.1 (maximum degree regime, complete linear resolution)**: for every `Delta >= 132`,
the maximum weak local deficiency and maximum local deficiency over all simple graphs of maximum
degree `Delta`, and over all connected simple bipartite graphs of maximum degree `Delta`, all have
exact linear order of growth `Theta(Delta)`:
`Delta / 132 <= maxBipWeakLocalDefByDeg Delta <= maxWeakLocalDefByDeg Delta <=
maxLocalDefByDeg Delta <= Delta - 1` and
`maxBipWeakLocalDefByDeg Delta <= maxBipLocalDefByDeg Delta <= Delta - 2`. -/
theorem problem_6_1_max_deficiency_by_maxDegree (Delta : ℕ) (hD : 132 ≤ Delta) :
    Delta / 132 ≤ maxBipWeakLocalDefByDeg Delta ∧
    maxBipWeakLocalDefByDeg Delta ≤ maxWeakLocalDefByDeg Delta ∧
    maxWeakLocalDefByDeg Delta ≤ maxLocalDefByDeg Delta ∧
    maxLocalDefByDeg Delta ≤ Delta - 1 ∧
    maxBipWeakLocalDefByDeg Delta ≤ maxBipLocalDefByDeg Delta ∧
    maxBipLocalDefByDeg Delta ≤ Delta - 2 := by
  rcases pinsker_bipartite_expander_apex Delta hD with ⟨G₀, hdec₀, hconn₀, hbip₀, hmax₀, hw₀⟩
  have hbdd_ld : BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree = Delta ∧ localDef G = k} :=
    ⟨Delta - 1, fun _ ⟨_, G, _, hM, hk⟩ => hk ▸ hM ▸ (vizing_localDef_upper_bounds G).2.1⟩
  have hbdd_wl : BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.maxDegree = Delta ∧ weakLocalDef G = k} :=
    ⟨Delta - 1, fun _ ⟨_, G, _, hM, hk⟩ => hk ▸ hM ▸
      ((vizing_localDef_upper_bounds G).1.trans (vizing_localDef_upper_bounds G).2.1)⟩
  have hbdd_bld : BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = Delta ∧ localDef G = k} :=
    ⟨Delta - 2, fun _ ⟨_, G, _, _, hb, hM, hk⟩ =>
      hk ▸ hM ▸ (konig_bipartite_localDef_upper_bounds G hb).2.1⟩
  have hmem_bwl : weakLocalDef G₀ ∈
      {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.IsBipartite ∧ G.maxDegree = Delta ∧ weakLocalDef G = k} :=
    ⟨2 * Delta + 1, G₀, hdec₀, hconn₀, hbip₀, hmax₀, rfl⟩
  have hmem_wl : weakLocalDef G₀ ∈
      {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.maxDegree = Delta ∧ weakLocalDef G = k} :=
    ⟨2 * Delta + 1, G₀, hdec₀, hmax₀, rfl⟩
  have h1 : Delta / 132 ≤ maxBipWeakLocalDefByDeg Delta :=
    hw₀.trans (le_csSup (hbdd_wl.mono fun _ h => by
        rcases h with ⟨n, G, hd, _, _, hM, hk⟩; exact ⟨n, G, hd, hM, hk⟩)
      hmem_bwl)
  have h2 : maxBipWeakLocalDefByDeg Delta ≤ maxWeakLocalDefByDeg Delta :=
    csSup_le ⟨_, hmem_bwl⟩ fun _ ⟨n, G, hd, _, _, hM, hk⟩ => le_csSup hbdd_wl ⟨n, G, hd, hM, hk⟩
  have h3 : maxWeakLocalDefByDeg Delta ≤ maxLocalDefByDeg Delta :=
    csSup_le ⟨_, hmem_wl⟩ fun _ ⟨n, G, hd, hM, hk⟩ =>
      (hk ▸ (deficiency_hierarchy_and_zero_iff G).1).trans (le_csSup hbdd_ld ⟨n, G, hd, hM, rfl⟩)
  have h4 : maxLocalDefByDeg Delta ≤ Delta - 1 :=
    csSup_le ⟨localDef G₀, 2 * Delta + 1, G₀, hdec₀, hmax₀, rfl⟩
      fun _ ⟨_, G, _, hM, hk⟩ => hk ▸ hM ▸ (vizing_localDef_upper_bounds G).2.1
  have h5 : maxBipWeakLocalDefByDeg Delta ≤ maxBipLocalDefByDeg Delta :=
    csSup_le ⟨_, hmem_bwl⟩ fun _ ⟨n, G, hd, hc, hb, hM, hk⟩ =>
      (hk ▸ (deficiency_hierarchy_and_zero_iff G).1).trans
        (le_csSup hbdd_bld ⟨n, G, hd, hc, hb, hM, rfl⟩)
  have h6 : maxBipLocalDefByDeg Delta ≤ Delta - 2 :=
    csSup_le ⟨localDef G₀, 2 * Delta + 1, G₀, hdec₀, hconn₀, hbip₀, hmax₀, rfl⟩
      fun _ ⟨_, G, _, _, hb, hM, hk⟩ =>
        hk ▸ hM ▸ (konig_bipartite_localDef_upper_bounds G hb).2.1
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Problem 6.1 (order regime, complete linear resolution)**: for every `N >= 265`, the maximum
weak local deficiency and maximum local deficiency over all simple graphs of order `N`, and over
all connected simple bipartite graphs of order `N`, all have exact linear order of growth
`Theta(N)`:
`(N - 2) / 264 <= maxBipWeakLocalDefByOrder N <= maxWeakLocalDefByOrder N <=
maxLocalDefByOrder N <= N - 2` and
`maxBipWeakLocalDefByOrder N <= maxBipLocalDefByOrder N <= N - 3`. -/
theorem problem_6_1_max_deficiency_by_order (N : ℕ) (hN : 265 ≤ N) :
    (N - 2) / 264 ≤ maxBipWeakLocalDefByOrder N ∧
    maxBipWeakLocalDefByOrder N ≤ maxWeakLocalDefByOrder N ∧
    maxWeakLocalDefByOrder N ≤ maxLocalDefByOrder N ∧
    maxLocalDefByOrder N ≤ N - 2 ∧
    maxBipWeakLocalDefByOrder N ≤ maxBipLocalDefByOrder N ∧
    maxBipLocalDefByOrder N ≤ N - 3 := by
  classical
  let n := (N - 1) / 2
  let extra := (N - 1) % 2
  have hN_eq : 2 * n + 1 + extra = N := by omega
  rcases h_18 n extra (by omega) (by omega) with
    ⟨G₁, _, hconn₁, hbip₁, _, hw₁⟩
  let eN : Fin (2 * n + 1 + extra) ≃ Fin N := finCongr hN_eq
  let G₀ : SimpleGraph (Fin N) := G₁.map eN.toEmbedding
  have iso : G₁ ≃g G₀ := SimpleGraph.Iso.map eN G₁
  have hconn₀ : G₀.Connected := iso.connected_iff.1 hconn₁
  have hbip₀ : G₀.IsBipartite := by
    rcases hbip₁ with ⟨col⟩; exact ⟨SimpleGraph.Coloring.mk (fun v => col (iso.symm v))
      (fun h => col.valid (iso.symm.map_rel_iff.2 h))⟩
  have hw₀ : (N - 2) / 264 ≤ weakLocalDef G₀ := by
    rw [← (iso_inv iso).2.2]; exact (show (N - 2) / 264 ≤ n / 132 by omega).trans hw₁
  have hbdd_ld : BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin N), localDef G = k} :=
    ⟨N - 2, fun _ ⟨G, hk⟩ => by
      have := (vizing_localDef_upper_bounds G).2.2; rw [Fintype.card_fin] at this; exact hk ▸ this⟩
  have hbdd_wl : BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin N), weakLocalDef G = k} :=
    ⟨N - 2, fun _ ⟨G, hk⟩ => by
      have h := (vizing_localDef_upper_bounds G).1.trans (vizing_localDef_upper_bounds G).2.2
      rw [Fintype.card_fin] at h; exact hk ▸ h⟩
  have hbdd_bld : BddAbove {k : ℕ | ∃ G : SimpleGraph (Fin N),
      G.Connected ∧ G.IsBipartite ∧ localDef G = k} :=
    ⟨N - 3, fun _ ⟨G, _, hb, hk⟩ => by
      have h := (konig_bipartite_localDef_upper_bounds G hb).2.2.1
      rw [Fintype.card_fin] at h; exact hk ▸ h⟩
  have hmem_bwl : weakLocalDef G₀ ∈
      {k : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.IsBipartite ∧ weakLocalDef G = k} :=
    ⟨G₀, hconn₀, hbip₀, rfl⟩
  refine ⟨hw₀.trans (le_csSup (hbdd_wl.mono (fun _ h => by rcases h with ⟨G, _, _, hk⟩; exact ⟨G,
    hk⟩)) hmem_bwl),
    csSup_le ⟨_, hmem_bwl⟩ fun _ ⟨G, _, _, hk⟩ => le_csSup hbdd_wl ⟨G, hk⟩,
    csSup_le ⟨_, G₀, rfl⟩ fun _ ⟨G, hk⟩ =>
      (hk ▸ (deficiency_hierarchy_and_zero_iff G).1).trans (le_csSup hbdd_ld ⟨G, rfl⟩),
    csSup_le ⟨_, G₀, rfl⟩ fun _ ⟨G, hk⟩ => by
      have h := (vizing_localDef_upper_bounds G).2.2; rw [Fintype.card_fin] at h; exact hk ▸ h,
    csSup_le ⟨_, hmem_bwl⟩ fun _ ⟨G, hc, hb, hk⟩ =>
      (hk ▸ (deficiency_hierarchy_and_zero_iff G).1).trans (le_csSup hbdd_bld ⟨G, hc, hb, rfl⟩),
    csSup_le ⟨_, G₀, hconn₀, hbip₀, rfl⟩ fun _ ⟨G, _, hb, hk⟩ => by
      have h := (konig_bipartite_localDef_upper_bounds G hb).2.2.1
      rw [Fintype.card_fin] at h; exact hk ▸ h⟩

private instance instDecidableProjPlaneNormVec (F : Type*) [Zero F] [One F] [DecidableEq F] :
    DecidablePred (projPlaneNormVec F) := fun v => by
  unfold projPlaneNormVec; infer_instance
open Finset in
private lemma h_68 (F : Type*) [Field F] [Fintype F]
    [DecidablePred (projPlaneNormVec F)] :
    Fintype.card {v : Fin 3 → F // projPlaneNormVec F v} =
      Fintype.card F ^ 2 + Fintype.card F + 1 := by
  classical
  let q := Fintype.card F
  let S : Finset (Fin 3 → F) := Finset.univ.filter (projPlaneNormVec F)
  let S₀ : Finset (Fin 3 → F) := Finset.univ.image fun p : F × F => ![1, p.1, p.2]
  let S₁ : Finset (Fin 3 → F) := Finset.univ.image fun a : F => ![0, 1, a]
  let S₂ : Finset (Fin 3 → F) := {![0, 0, 1]}
  have hS : S = S₀ ∪ (S₁ ∪ S₂) := by
    ext v
    simp only [S, S₀, S₁, S₂, mem_filter, mem_univ, true_and, mem_union,
      mem_image, mem_singleton, projPlaneNormVec]
    constructor
    · rintro (h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
      · exact Or.inl ⟨(v 1, v 2), funext fun i => by fin_cases i <;> simp [h0]⟩
      · exact Or.inr (Or.inl ⟨v 2, funext fun i => by fin_cases i <;> simp [h0, h1]⟩)
      · exact Or.inr (Or.inr (funext fun i => by fin_cases i <;> simp [h0, h1, h2]))
    · rintro (⟨⟨a, b⟩, rfl⟩ | ⟨a, rfl⟩ | rfl) <;> simp
  have hd12 : Disjoint S₁ S₂ := disjoint_left.2 fun v hv1 hv2 => by
    rcases mem_image.1 hv1 with ⟨a, _, rfl⟩
    have := congrFun (mem_singleton.1 hv2) 1; simp at this
  have hd0 : Disjoint S₀ (S₁ ∪ S₂) := disjoint_left.2 fun v hv0 hv12 => by
    rcases mem_image.1 hv0 with ⟨⟨a, b⟩, _, rfl⟩
    rcases mem_union.1 hv12 with hv1 | hv2
    · rcases mem_image.1 hv1 with ⟨c, _, heq⟩; have := congrFun heq 0; simp at this
    · have := congrFun (mem_singleton.1 hv2) 0; simp at this
  have hc0 : S₀.card = q ^ 2 := by
    rw [card_image_of_injective _ fun p₁ p₂ h =>
      Prod.ext (by simpa using congrFun h 1) (by simpa using congrFun h 2)]
    simp [q, sq]
  have hc1 : S₁.card = q := by
    rw [card_image_of_injective _ fun a₁ a₂ h => by simpa using congrFun h 2]
    simp [q]
  rw [Fintype.card_subtype]; change S.card = _
  rw [hS, card_union_of_disjoint hd0,
    card_union_of_disjoint hd12, hc0, hc1, card_singleton]
  ring
private def h_16 {F : Type*} [Field F] [DecidableEq F]
    (v : Fin 3 → F) (hv : v ≠ 0) : {w : Fin 3 → F // projPlaneNormVec F w} :=
  if h0 : v 0 ≠ 0 then
    ⟨fun i => (v 0)⁻¹ * v i, Or.inl (inv_mul_cancel₀ h0)⟩
  else if h1 : v 1 ≠ 0 then
    ⟨fun i => (v 1)⁻¹ * v i, Or.inr (Or.inl ⟨by simp [Classical.not_not.1 h0], inv_mul_cancel₀ h1⟩)⟩
  else
    ⟨fun i => (v 2)⁻¹ * v i, Or.inr (Or.inr ⟨by simp [Classical.not_not.1 h0],
      by simp [Classical.not_not.1 h1], inv_mul_cancel₀ fun h2 => hv (funext fun i => by
        fin_cases i
        · exact Classical.not_not.1 h0
        · exact Classical.not_not.1 h1
        · exact h2)⟩)⟩
private lemma h_34 {F : Type*} [Field F]
    (p₁ p₂ : {v : Fin 3 → F // projPlaneNormVec F v}) :
    ∃ l : {w : Fin 3 → F // projPlaneNormVec F w},
      p₁.1 0 * l.1 0 + p₁.1 1 * l.1 1 + p₁.1 2 * l.1 2 = 0 ∧
      p₂.1 0 * l.1 0 + p₂.1 1 * l.1 1 + p₂.1 2 * l.1 2 = 0 := by
  classical
  let c : Fin 3 → F := ![p₁.1 1 * p₂.1 2 - p₁.1 2 * p₂.1 1, p₁.1 2 * p₂.1 0 - p₁.1 0 * p₂.1 2,
      p₁.1 0 * p₂.1 1 - p₁.1 1 * p₂.1 0]
  have hscale : ∀ (v : Fin 3 → F) (hv : v ≠ 0) (u : Fin 3 → F),
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 →
      u 0 * (h_16 v hv).1 0 + u 1 * (h_16 v hv).1 1 +
        u 2 * (h_16 v hv).1 2 = 0 := by
    classical
    intro v hv u hdot
    unfold h_16
    by_cases h0 : v 0 ≠ 0
    · simp only [dif_pos h0]
      calc u 0 * ((v 0)⁻¹ * v 0) + u 1 * ((v 0)⁻¹ * v 1) + u 2 * ((v 0)⁻¹ * v 2)
          = (v 0)⁻¹ * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by ring
        _ = 0 := by rw [hdot, mul_zero]
    · simp only [dif_neg h0]; by_cases h1 : v 1 ≠ 0
      · simp only [dif_pos h1]
        calc u 0 * ((v 1)⁻¹ * v 0) + u 1 * ((v 1)⁻¹ * v 1) + u 2 * ((v 1)⁻¹ * v 2)
            = (v 1)⁻¹ * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by ring
          _ = 0 := by rw [hdot, mul_zero]
      · simp only [dif_neg h1]
        calc u 0 * ((v 2)⁻¹ * v 0) + u 1 * ((v 2)⁻¹ * v 1) + u 2 * ((v 2)⁻¹ * v 2)
            = (v 2)⁻¹ * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) := by ring
          _ = 0 := by rw [hdot, mul_zero]
  by_cases hc : c ≠ 0
  · exact ⟨h_16 c hc, hscale c hc p₁.1 (by dsimp [c]; ring),
      hscale c hc p₂.1 (by dsimp [c]; ring)⟩
  · have hcz : c = 0 := Classical.not_not.1 hc; have hp_eq : p₁ = p₂ := by
      have h0 : p₁.1 1 * p₂.1 2 - p₁.1 2 * p₂.1 1 = 0 := by simpa [c] using congrFun hcz 0
      have h1 : p₁.1 2 * p₂.1 0 - p₁.1 0 * p₂.1 2 = 0 := by simpa [c] using congrFun hcz 1
      have h2 : p₁.1 0 * p₂.1 1 - p₁.1 1 * p₂.1 0 = 0 := by simpa [c] using congrFun hcz 2
      apply Subtype.ext; funext i
      rcases p₁.2 with ha | ⟨ha0, ha1⟩ | ⟨ha0, ha1, ha2⟩ <;>
        rcases p₂.2 with hb | ⟨hb0, hb1⟩ | ⟨hb0, hb1, hb2⟩
      · fin_cases i
        · simp [ha, hb]
        · rw [ha, hb, one_mul, mul_one] at h2; exact (sub_eq_zero.1 h2).symm
        · rw [ha, hb, mul_one, one_mul] at h1; exact sub_eq_zero.1 h1
      · simp [ha, hb0, hb1] at h2
      · simp [ha, hb0, hb2] at h1
      · simp [ha0, ha1, hb] at h2
      · fin_cases i
        · simp [ha0, hb0]
        · simp [ha1, hb1]
        · rw [ha1, hb1, one_mul, mul_one] at h0; exact (sub_eq_zero.1 h0).symm
      · simp [ha1, hb1, hb2] at h0
      · simp [ha0, ha2, hb] at h1
      · simp [ha1, ha2, hb1] at h0
      · fin_cases i <;> simp [ha0, ha1, ha2, hb0, hb1, hb2]
    subst hp_eq; rcases p₁.2 with h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · have hv : (![-p₁.1 1, (1 : F), 0] : Fin 3 → F) ≠ 0 :=
        fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h 1)
      exact ⟨h_16 _ hv, hscale _ hv p₁.1 (by simp [h0]),
        hscale _ hv p₁.1 (by simp [h0])⟩
    · exact ⟨⟨![1, 0, 0], Or.inl rfl⟩, by simp [h0], by simp [h0]⟩
    · exact ⟨⟨![1, 0, 0], Or.inl rfl⟩, by simp [h0], by simp [h0]⟩

open Finset in
private lemma h_52 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (projPlaneNormVec F)]
    (v : {w : Fin 3 → F // projPlaneNormVec F w}) :
    (Finset.univ.filter fun u : {w : Fin 3 → F // projPlaneNormVec F w} =>
      v.1 0 * u.1 0 + v.1 1 * u.1 1 + v.1 2 * u.1 2 = 0).card = Fintype.card F + 1 := by
  let q := Fintype.card F
  let S := Finset.univ.filter fun u : {w : Fin 3 → F // projPlaneNormVec F w} =>
    v.1 0 * u.1 0 + v.1 1 * u.1 1 + v.1 2 * u.1 2 = 0
  have hmap : S.card = (Finset.univ.filter fun u : Fin 3 → F =>
      projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0).card := by
    refine card_bij (fun u _ => u.1)
      (fun u hu => mem_filter.2 ⟨mem_univ _, u.2, (mem_filter.1 hu).2⟩)
      (fun _ _ _ _ => Subtype.ext)
      (fun u hu => ⟨⟨u, (mem_filter.1 hu).2.1⟩,
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩, rfl⟩)
  rw [hmap]
  rcases v.2 with hv0 | ⟨hv0, hv1⟩ | ⟨hv0, hv1, hv2⟩
  · by_cases hv1 : v.1 1 = 0
    · by_cases hv2 : v.1 2 = 0
      · have heq : (Finset.univ.filter fun u : Fin 3 → F =>
            projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
            insert (![0, 0, 1] : Fin 3 → F) (Finset.univ.image fun a : F => ![0, 1, a]) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, hv0, hv1, hv2, one_mul,
            zero_mul, add_zero, mem_insert, mem_image]
          constructor
          · rintro ⟨h1 | ⟨_, h1⟩ | ⟨_, h1, h2⟩, hu0⟩
            · exact absurd (hu0.symm.trans h1) zero_ne_one
            · exact Or.inr ⟨u 2, funext fun i => by fin_cases i <;> simp [hu0, h1]⟩
            · exact Or.inl (funext fun i => by fin_cases i <;> simp [hu0, h1, h2])
          · rintro (rfl | ⟨a, rfl⟩) <;> simp [projPlaneNormVec]
        rw [heq, card_insert_of_notMem (by
          simp only [mem_image, mem_univ, true_and, not_exists]
          intro a h; have hc := congrFun h 1; simp at hc),
          card_image_of_injective _ (fun a b h => by simpa using congrFun h 2),
          card_univ, add_comm]
      · have heq : (Finset.univ.filter fun u : Fin 3 → F =>
            projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
            insert (![0, 1, 0] : Fin 3 → F)
              (Finset.univ.image fun a : F => ![1, a, -(v.1 2)⁻¹]) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, hv0, hv1, one_mul, zero_mul,
            add_zero, mem_insert, mem_image, projPlaneNormVec]
          constructor
          · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hdot⟩
            · right; refine ⟨u 1, funext fun i => ?_⟩
              have hu2 : u 2 = -(v.1 2)⁻¹ := by
                apply mul_left_cancel₀ hv2; rw [mul_neg, mul_inv_cancel₀ hv2]
                rw [h0] at hdot; exact eq_neg_of_add_eq_zero_right hdot
              fin_cases i <;> simp [h0, hu2]
            · left
              have hu2 : u 2 = 0 := (mul_eq_zero.1 (by simpa [h0] using hdot)).resolve_left hv2
              funext i; fin_cases i <;> simp [h0, h1, hu2]
            · simp [h0, h2, hv2] at hdot
          · rintro (rfl | ⟨a, rfl⟩)
            · simp
            · refine ⟨Or.inl rfl, ?_⟩; simp [mul_inv_cancel₀ hv2]
        rw [heq, card_insert_of_notMem (by
          simp only [mem_image, mem_univ, true_and, not_exists]
          intro a h; have hc := congrFun h 0; simp at hc),
          card_image_of_injective _ (fun a b h => by simpa using congrFun h 1),
          card_univ, add_comm]
    · have heq : ∀ hv2 : v.1 2 ≠ 0, (Finset.univ.filter fun u : Fin 3 → F =>
          projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
          insert (![0, 1, -(v.1 2)⁻¹ * v.1 1] : Fin 3 → F)
            (Finset.univ.image fun a : F => ![1, -(v.1 1)⁻¹ * (1 + v.1 2 * a), a]) := by
        intro hv2; ext u; simp only [mem_filter, mem_univ, true_and, hv0, one_mul,
          mem_insert, mem_image, projPlaneNormVec]
        constructor
        · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hdot⟩
          · right; refine ⟨u 2, funext fun i => ?_⟩
            have hu1 : u 1 = -(v.1 1)⁻¹ * (1 + v.1 2 * u 2) := mul_left_cancel₀ hv1 (by
              rw [show v.1 1 * (-(v.1 1)⁻¹ * (1 + v.1 2 * u 2)) =
                -(v.1 1 * (v.1 1)⁻¹) * (1 + v.1 2 * u 2) by ring, mul_inv_cancel₀ hv1]
              rw [h0] at hdot
              calc v.1 1 * u 1 = -(1 + v.1 2 * u 2) :=
                    eq_neg_of_add_eq_zero_left (by linear_combination hdot)
                _ = -1 * (1 + v.1 2 * u 2) := by ring)
            fin_cases i <;> simp [h0, hu1]
          · left; funext i; have hu2 : u 2 = -(v.1 2)⁻¹ * v.1 1 := mul_left_cancel₀ hv2 (by
              rw [show v.1 2 * (-(v.1 2)⁻¹ * v.1 1) = -(v.1 2 * (v.1 2)⁻¹) * v.1 1 by ring,
                mul_inv_cancel₀ hv2]
              simp only [h0, h1, mul_one, zero_add] at hdot
              refine Eq.trans (show _ = -v.1 1 from eq_neg_of_add_eq_zero_right hdot) ?_
              exact by ring)
            fin_cases i <;> simp [h0, h1, hu2]
          · simp [h0, h1, h2, hv2] at hdot
        · rintro (rfl | ⟨a, rfl⟩)
          · refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
            simp [mul_neg, ← mul_assoc, mul_inv_cancel₀ hv2]
          · refine ⟨Or.inl rfl, ?_⟩
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
            rw [show v.1 1 * (-(v.1 1)⁻¹ * (1 + v.1 2 * a)) =
              -(v.1 1 * (v.1 1)⁻¹) * (1 + v.1 2 * a) by ring, mul_inv_cancel₀ hv1]; ring
      by_cases hv2 : v.1 2 = 0
      · have heq' : (Finset.univ.filter fun u : Fin 3 → F =>
            projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
            insert (![0, 0, 1] : Fin 3 → F)
              (Finset.univ.image fun a : F => ![1, -(v.1 1)⁻¹, a]) := by
          ext u
          simp only [mem_filter, mem_univ, true_and, hv0, hv2, one_mul, zero_mul,
            add_zero, mem_insert, mem_image, projPlaneNormVec]
          constructor
          · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hdot⟩
            · right; refine ⟨u 2, funext fun i => ?_⟩
              have hu1 : u 1 = -(v.1 1)⁻¹ := mul_left_cancel₀ hv1 (by
                rw [mul_neg, mul_inv_cancel₀ hv1]; rw [h0] at hdot
                exact eq_neg_of_add_eq_zero_right hdot)
              fin_cases i <;> simp [h0, hu1]
            · simp [h0, h1, hv1] at hdot
            · exact Or.inl (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
          · rintro (rfl | ⟨a, rfl⟩)
            · simp
            · exact ⟨Or.inl rfl, by simp [mul_inv_cancel₀ hv1]⟩
        rw [heq', card_insert_of_notMem (by
          simp only [mem_image, mem_univ, true_and, not_exists]
          intro a h; have hc := congrFun h 0; simp at hc),
          card_image_of_injective _ (fun a b h => by simpa using congrFun h 2),
          card_univ, add_comm]
      · rw [heq hv2, card_insert_of_notMem (by
          simp only [mem_image, mem_univ, true_and, not_exists]
          intro a h; have hc := congrFun h 0; simp at hc),
          card_image_of_injective _ (fun a b h => by simpa using congrFun h 2),
          card_univ, add_comm]
  · by_cases hv2 : v.1 2 = 0
    · have heq : (Finset.univ.filter fun u : Fin 3 → F =>
          projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
          insert (![0, 0, 1] : Fin 3 → F) (Finset.univ.image fun a : F => ![1, 0, a]) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, hv0, hv1, hv2, zero_mul,
          one_mul, zero_add, add_zero, mem_insert, mem_image]
        constructor
        · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hu1⟩
          · exact Or.inr ⟨u 2, funext fun i => by fin_cases i <;> simp [h0, hu1]⟩
          · exact absurd (hu1.symm.trans h1) zero_ne_one
          · exact Or.inl (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
        · rintro (rfl | ⟨a, rfl⟩) <;> simp [projPlaneNormVec]
      rw [heq, card_insert_of_notMem (by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro a h; have hc := congrFun h 0; simp at hc),
        card_image_of_injective _ (fun a b h => by simpa using congrFun h 2),
        card_univ, add_comm]
    · have heq : (Finset.univ.filter fun u : Fin 3 → F =>
          projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
          insert (![0, 1, -(v.1 2)⁻¹] : Fin 3 → F)
            (Finset.univ.image fun a : F => ![1, -v.1 2 * a, a]) := by
        ext u
        simp only [mem_filter, mem_univ, true_and, hv0, hv1, zero_mul, one_mul,
          zero_add, mem_insert, mem_image, projPlaneNormVec]
        constructor
        · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hdot⟩
          · right; refine ⟨u 2, funext fun i => ?_⟩
            have hu1 : u 1 = -v.1 2 * u 2 := by
              refine Eq.trans (show _ = -(v.1 2 * u 2) from eq_neg_of_add_eq_zero_left hdot) ?_
              exact by ring
            fin_cases i <;> simp [h0, hu1]
          · left; funext i; have hu2 : u 2 = -(v.1 2)⁻¹ := mul_left_cancel₀ hv2 (by
              rw [mul_neg, mul_inv_cancel₀ hv2]; rw [h1] at hdot
              exact eq_neg_of_add_eq_zero_right hdot)
            fin_cases i <;> simp [h0, h1, hu2]
          · simp [h1, h2, hv2] at hdot
        · rintro (rfl | ⟨a, rfl⟩)
          · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by simp [mul_inv_cancel₀ hv2]⟩
          · exact ⟨Or.inl rfl, by simp⟩
      rw [heq, card_insert_of_notMem (by
        simp only [mem_image, mem_univ, true_and, not_exists]
        intro a h; have hc := congrFun h 0; simp at hc),
        card_image_of_injective _ (fun a b h => by simpa using congrFun h 2),
        card_univ, add_comm]
  · have heq : (Finset.univ.filter fun u : Fin 3 → F =>
        projPlaneNormVec F u ∧ v.1 0 * u 0 + v.1 1 * u 1 + v.1 2 * u 2 = 0) =
        insert (![0, 1, 0] : Fin 3 → F) (Finset.univ.image fun a : F => ![1, a, 0]) := by
      ext u
      simp only [mem_filter, mem_univ, true_and, hv0, hv1, hv2, zero_mul, one_mul,
        zero_add, mem_insert, mem_image]
      constructor
      · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hu2⟩
        · exact Or.inr ⟨u 1, funext fun i => by fin_cases i <;> simp [h0, hu2]⟩
        · exact Or.inl (funext fun i => by fin_cases i <;> simp [h0, h1, hu2])
        · exact absurd (hu2.symm.trans h2) zero_ne_one
      · rintro (rfl | ⟨a, rfl⟩) <;> simp [projPlaneNormVec]
    rw [heq, card_insert_of_notMem (by
      simp only [mem_image, mem_univ, true_and, not_exists]
      intro a h; have hc := congrFun h 0; simp at hc),
      card_image_of_injective _ (fun a b h => by simpa using congrFun h 1),
      card_univ, add_comm]

open Finset SimpleGraph in
/-- **Explicit projective-plane bipartite apex construction (asymptotic local-deficiency slope
`1 / 3`)**: for every finite field `F` of cardinality `q`, the graph `Pi_F = projPlaneApexGraph F`
is connected, simple, and bipartite of order `2 * (q^2 + q + 1) + 1` and maximum degree
`Delta = q^2 + q + 1`, with `q^2 + q <= 3 * def_loc(Pi_F) + 3 * q + 2` (equivalently
`def_loc(Pi_F) >= ceil((q^2 - 2 * q - 2) / 3) = Delta / 3 - O(sqrt Delta)`). In particular, such
explicit graphs exist for every prime power `q = p ^ m` (`p` prime, `m >= 1`). -/
theorem projectivePlane_apex_localDef_lower_bound (F : Type*) [Field F] [Fintype F]
    [DecidablePred (projPlaneNormVec F)] [DecidableRel (projPlaneApexGraph F).Adj] :
    let q := Fintype.card F; let G := projPlaneApexGraph F
    G.Connected ∧ G.IsBipartite ∧
    Fintype.card (Unit ⊕ {v : Fin 3 → F // projPlaneNormVec F v} ⊕
      {l : Fin 3 → F // projPlaneNormVec F l}) = 2 * (q ^ 2 + q + 1) + 1 ∧
    G.maxDegree = q ^ 2 + q + 1 ∧
    q ^ 2 + q ≤ 3 * localDef G + 3 * q + 2 := by
  classical
  intro q G
  have hcardP : Fintype.card {v : Fin 3 → F // projPlaneNormVec F v} = q ^ 2 + q + 1 :=
    h_68 F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hconn : G.Connected := by
    refine Connected.mk fun x y => ?_
    have to0 : ∀ z, G.Reachable (Sum.inl ()) z := by
      rintro (⟨⟩ | (p | l))
      · exact Reachable.refl _
      · exact Adj.reachable trivial
      · rcases h_34 l l with ⟨p, hlp, _⟩
        have hpl : G.Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr l)) := by
          change p.1 0 * l.1 0 + p.1 1 * l.1 1 + p.1 2 * l.1 2 = 0
          calc p.1 0 * l.1 0 + p.1 1 * l.1 1 + p.1 2 * l.1 2
              = l.1 0 * p.1 0 + l.1 1 * p.1 1 + l.1 2 * p.1 2 := by ring
            _ = 0 := hlp
        exact (Adj.reachable (v := Sum.inr (Sum.inl p)) trivial).trans hpl.reachable
    exact (to0 x).symm.trans (to0 y)
  have hbip : G.IsBipartite := ⟨SimpleGraph.Coloring.mk
      (fun x => match x with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr _) => 0)
      (fun {x y} h => by
        rcases x with ⟨⟩ | (p | l) <;> rcases y with ⟨⟩ | (p' | l') <;>
          simp [G, projPlaneApexGraph] at h ⊢)⟩
  have hdeg0 : G.degree (Sum.inl ()) = q ^ 2 + q + 1 := by
    rw [← card_neighborFinset_eq_degree]
    have : G.neighborFinset (Sum.inl ()) = Finset.univ.image
        (fun p : {v : Fin 3 → F // projPlaneNormVec F v} => Sum.inr (Sum.inl p)) := by
      ext x; rw [mem_neighborFinset]
      refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; trivial⟩
      rcases x with ⟨⟩ | (p | _); exacts [h.elim, mem_image_of_mem _ (mem_univ p), h.elim]
    rw [this, card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
      card_univ, hcardP]
  have hdegP : ∀ p, G.degree (Sum.inr (Sum.inl p)) = q + 2 := fun p => by
    rw [← card_neighborFinset_eq_degree]
    let ls : Finset (Unit ⊕ {v : Fin 3 → F // projPlaneNormVec F v} ⊕
        {v : Fin 3 → F // projPlaneNormVec F v}) :=
      (Finset.univ.filter fun l : {v : Fin 3 → F // projPlaneNormVec F v} =>
        p.1 0 * l.1 0 + p.1 1 * l.1 1 + p.1 2 * l.1 2 = 0).image (fun l => Sum.inr (Sum.inr l))
    have heq : G.neighborFinset (Sum.inr (Sum.inl p)) = insert (Sum.inl ()) ls := by
      ext x; rw [mem_neighborFinset]
      rcases x with ⟨⟩ | (p' | l) <;> simp [G, projPlaneApexGraph, ls]
    rw [heq, card_insert_of_notMem (by simp [ls]),
      card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
      h_52 p]
  have hdegL : ∀ l, G.degree (Sum.inr (Sum.inr l)) = q + 1 := fun l => by
    rw [← card_neighborFinset_eq_degree]
    let ps : Finset (Unit ⊕ {v : Fin 3 → F // projPlaneNormVec F v} ⊕
        {v : Fin 3 → F // projPlaneNormVec F v}) :=
      (Finset.univ.filter fun p : {v : Fin 3 → F // projPlaneNormVec F v} =>
        l.1 0 * p.1 0 + l.1 1 * p.1 1 + l.1 2 * p.1 2 = 0).image (fun p => Sum.inr (Sum.inl p))
    have heq : G.neighborFinset (Sum.inr (Sum.inr l)) = ps := by
      ext x; rw [mem_neighborFinset]; rcases x with ⟨⟩ | (p | l')
      · simp [G, projPlaneApexGraph, ps]
      · simp only [G, projPlaneApexGraph, ps, mem_image, mem_filter,
          mem_univ, true_and, Sum.inr.injEq, Sum.inl.injEq, exists_eq_right,
          mul_comm (l.1 _)]
      · simp [G, projPlaneApexGraph, ps]
    rw [heq, card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)), h_52 l]
  have hmax : G.maxDegree = q ^ 2 + q + 1 := le_antisymm
    (maxDegree_le_of_forall_degree_le G (q ^ 2 + q + 1) fun x => by
      rcases x with ⟨⟩ | (p | l)
      · exact hdeg0.le
      · rw [hdegP p]; have := Nat.one_le_pow 2 q (by omega); omega
      · rw [hdegL l]; have := Nat.one_le_pow 2 q (by omega); omega)
    (by have := G.degree_le_maxDegree (Sum.inl ()); omega)
  have hld : q ^ 2 + q ≤ 3 * localDef G + 3 * q + 2 := by
    rcases h_14 G with ⟨f, hf, hfl⟩
    set k := localDef G
    let S0 := incidentColorFinset G f (Sum.inl ())
    have hS0c : S0.card = q ^ 2 + q + 1 := by rw [card_icf G hf, hdeg0]
    have hne : S0.Nonempty := card_pos.1 (by omega)
    rcases (h_40 G f (Sum.inl ()) _).1 (S0.min'_mem hne) with ⟨u₁, hu₁, hmin⟩
    rcases (h_40 G f (Sum.inl ()) _).1 (S0.max'_mem hne) with
      ⟨u₂, hu₂, hmax'⟩
    have hgap : (q ^ 2 + q : ℤ) ≤ S0.max' hne - S0.min' hne := by
      have hsub : S0 ⊆ Finset.Icc (S0.min' hne) (S0.max' hne) :=
        fun c hc => mem_Icc.2 ⟨S0.min'_le c hc, S0.le_max' c hc⟩
      have hc := card_le_card hsub; rw [Int.card_Icc, hS0c] at hc
      have hle' : S0.min' hne ≤ S0.max' hne := S0.min'_le _ (S0.max'_mem hne)
      have hcz : ((q ^ 2 + q + 1 : ℕ) : ℤ) ≤ S0.max' hne + 1 - S0.min' hne := by
        have h2 : ((S0.max' hne + 1 - S0.min' hne).toNat : ℤ) = S0.max' hne + 1 - S0.min' hne :=
          Int.toNat_of_nonneg (by omega)
        exact h2 ▸ Int.ofNat_le.2 hc
      push_cast at hcz; omega
    have hvspan : ∀ v x y, G.Adj v x → G.Adj v y →
        f s(v, y) - f s(v, x) ≤ (G.degree v : ℤ) + (k : ℤ) - 1 := by
      intro v x y hx hy; let A := incidentColorFinset G f v
      have hxA := (h_40 G f v _).2 ⟨x, hx, rfl⟩; have hyA := (h_40 G f v _).2 ⟨y, hy, rfl⟩
      have hneA : A.Nonempty := ⟨_, hxA⟩; have hlv : finsetLocalDef A ≤ k := hfl v
      rw [finsetLocalDef, dif_pos hneA] at hlv; have := A.min'_le _ hxA; have := A.le_max' _ hyA
      have hAc : A.card = G.degree v := card_icf G hf v; omega
    obtain ⟨p₁, rfl⟩ : ∃ p, u₁ = Sum.inr (Sum.inl p) := by
      rcases u₁ with ⟨⟩ | (p | l)
      · cases hu₁
      · exact ⟨p, rfl⟩
      · cases hu₁
    obtain ⟨p₂, rfl⟩ : ∃ p, u₂ = Sum.inr (Sum.inl p) := by
      rcases u₂ with ⟨⟩ | (p | l)
      · cases hu₂
      · exact ⟨p, rfl⟩
      · cases hu₂
    rcases h_34 p₁ p₂ with ⟨l, hl₁, hl₂⟩
    have hs1 := hvspan (Sum.inr (Sum.inl p₁)) (Sum.inl ()) (Sum.inr (Sum.inr l)) trivial hl₁
    have hs2 := hvspan (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inl p₁)) (Sum.inr (Sum.inl p₂))
      hl₁ hl₂
    have hs3 := hvspan (Sum.inr (Sum.inl p₂)) (Sum.inr (Sum.inr l)) (Sum.inl ()) hl₂ trivial
    rw [hdegP p₁] at hs1; rw [hdegL l] at hs2; rw [hdegP p₂] at hs3
    push_cast at hs1 hs2 hs3; rw [← hmin, ← hmax'] at hgap
    have e1 : f s(Sum.inl (), Sum.inr (Sum.inl p₁)) = f s(Sum.inr (Sum.inl p₁), Sum.inl ()) :=
      congrArg f Sym2.eq_swap
    have e2 : f s(Sum.inl (), Sum.inr (Sum.inl p₂)) = f s(Sum.inr (Sum.inl p₂), Sum.inl ()) :=
      congrArg f Sym2.eq_swap
    have e3 : f s(Sum.inr (Sum.inr l), Sum.inr (Sum.inl p₁)) =
        f s(Sum.inr (Sum.inl p₁), Sum.inr (Sum.inr l)) := congrArg f Sym2.eq_swap
    have e4 : f s(Sum.inr (Sum.inr l), Sum.inr (Sum.inl p₂)) =
        f s(Sum.inr (Sum.inl p₂), Sum.inr (Sum.inr l)) := congrArg f Sym2.eq_swap
    linarith
  refine ⟨hconn, hbip, ?_, hmax, hld⟩
  simp only [Fintype.card_sum, Fintype.card_unit, hcardP]; ring

/-- Prime-power specialization of `projectivePlane_apex_localDef_lower_bound`: for every prime `p`
and every `m >= 1`, letting `q = p ^ m`, there exists a connected simple bipartite graph `G` of
order `2 * (q^2 + q + 1) + 1` and maximum degree `q^2 + q + 1` with
`q^2 + q <= 3 * def_loc(G) + 3 * q + 2`. -/
theorem projectivePlane_apex_primePower (p m : ℕ) [Fact (Nat.Prime p)] (hm : 1 ≤ m) :
    let q := p ^ m
    ∃ (G : SimpleGraph (Fin (2 * (q ^ 2 + q + 1) + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = q ^ 2 + q + 1 ∧
      q ^ 2 + q ≤ 3 * localDef G + 3 * q + 2 := by
  classical
  intro q
  have hne : m ≠ 0 := by omega
  let F := GaloisField p m
  let _ : Fintype F := Fintype.ofFinite F
  have hq : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m hne
  let G₀ := projPlaneApexGraph F
  rcases projectivePlane_apex_localDef_lower_bound F with ⟨hconn, hbip, hcard, hmax, hld⟩
  rw [hq] at hcard hmax hld
  let eV := Fintype.equivFinOfCardEq hcard
  let G := G₀.map eV.toEmbedding
  have iso : G₀ ≃g G := SimpleGraph.Iso.map eV G₀
  refine ⟨G, inferInstance, iso.connected_iff.1 hconn, ?_, ?_, ?_⟩
  · rcases hbip with ⟨col⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => col (iso.symm v))
      (fun h => col.valid (iso.symm.map_rel_iff.2 h))⟩
  · have hmeq : G.maxDegree = G₀.maxDegree := le_antisymm
      (SimpleGraph.maxDegree_le_of_forall_degree_le G G₀.maxDegree fun v => by
        have h1 := iso.symm.degree_eq v; have h2 := G₀.degree_le_maxDegree (iso.symm v)
        convert h2 using 1; convert h1.symm)
      (SimpleGraph.maxDegree_le_of_forall_degree_le G₀ G.maxDegree fun u => by
        have h1 := iso.degree_eq u; have h2 := G.degree_le_maxDegree (iso u)
        convert h2 using 1; convert h1.symm)
    exact hmeq.trans hmax
  · rwa [← (iso_inv iso).2.1]

private lemma h_72 (c : ℕ) (hc : 1 ≤ c) : c ^ 3 ≤ 3 ^ c := by
  by_cases h3 : c < 3
  · rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, c = k + 3 := ⟨c - 3, by omega⟩
    induction k with
    | zero => omega
    | succ k ih =>
      have hstep : (k + 4) ^ 3 ≤ 3 * (k + 3) ^ 3 := by
        have e1 : (k + 4) ^ 3 = k ^ 3 + 12 * k ^ 2 + 48 * k + 64 := by ring
        have e2 : 3 * (k + 3) ^ 3 = 3 * k ^ 3 + 27 * k ^ 2 + 81 * k + 81 := by ring
        omega
      refine le_of_eq_of_le (show _ = (k + 4) ^ 3 from by ring) ?_
      refine le_trans (show _ ≤ 3 * (k + 3) ^ 3 from hstep) ?_
      refine le_of_le_of_eq (show _ ≤ 3 * 3 ^ (k + 3) from
        Nat.mul_le_mul_left 3 (ih (by omega) (by omega))) ?_
      exact by ring
private lemma h_55 (d : ℕ) (hd : 2 ≤ d) : d ^ 6 ≤ 3 ^ (d + 4) := by
  by_cases h6 : d < 6
  · have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 6 := ⟨d - 6, by omega⟩
    induction k with
    | zero => omega
    | succ k ih =>
      have hstep : (k + 7) ^ 6 ≤ 3 * (k + 6) ^ 6 := by
        have h1 : 6 * (k + 7) ≤ 7 * (k + 6) := by omega
        have h2 : (6 * (k + 7)) ^ 6 ≤ (7 * (k + 6)) ^ 6 := Nat.pow_le_pow_left h1 6
        have h3 : (7 : ℕ) ^ 6 ≤ 3 * 6 ^ 6 := by omega
        have h4 : (7 * (k + 6)) ^ 6 ≤ 3 * 6 ^ 6 * (k + 6) ^ 6 := by
          rw [mul_pow]; exact Nat.mul_le_mul_right _ h3
        rw [mul_pow] at h2
        exact Nat.le_of_mul_le_mul_left (by omega) (show 0 < 6 ^ 6 by omega)
      refine le_of_eq_of_le (show _ = (k + 7) ^ 6 from by ring) ?_
      refine le_trans (show _ ≤ 3 * (k + 6) ^ 6 from hstep) ?_
      refine le_of_le_of_eq (show _ ≤ 3 * 3 ^ (k + 6 + 4) from
        Nat.mul_le_mul_left 3 (ih (by omega) (by omega))) ?_
      exact by ring
open Finset SimpleGraph in
private lemma h_11 {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) :
    (T.edgeFinset.filter fun e => ∃ w ∈ p.support, w ∈ e).card + p.length =
      ∑ w ∈ p.support.toFinset, T.degree w := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton, exists_eq_left,
      Walk.length_nil, add_zero, List.toFinset_cons, List.toFinset_nil,
      Finset.insert_empty, Finset.sum_singleton]
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun e he => Sym2.Mem.other (mem_filter.1 he).2)
      (fun e he => (mem_neighborFinset ..).2 (by
        have h1 : e ∈ T.edgeSet := mem_edgeFinset.1 (mem_filter.1 he).1
        rw [← Sym2.other_spec (mem_filter.1 he).2] at h1; exact T.mem_edgeSet.1 h1))
      (fun e₁ h₁ e₂ h₂ heq => by
        rw [← Sym2.other_spec (mem_filter.1 h₁).2, ← Sym2.other_spec (mem_filter.1 h₂).2, heq])
      (fun z hz => ⟨s(_, z), mem_filter.2
        ⟨mem_edgeFinset.2 ((T.mem_neighborFinset _ z).1 hz), Sym2.mem_mk_left _ z⟩, by
        rcases Sym2.eq_iff.1 (Sym2.other_spec (Sym2.mem_mk_left _ z)) with ⟨_, h⟩ | ⟨h1, h2⟩
        exacts [h, h2.trans h1]⟩)
  | @cons a c b hac r ihr =>
    have han : a ∉ r.support := ((Walk.cons_isPath_iff hac r).1 hp).2
    let Er := T.edgeFinset.filter fun e => ∃ w ∈ r.support, w ∈ e
    let Ea := ((T.neighborFinset a).erase c).image fun z => s(a, z)
    have hunion : (T.edgeFinset.filter fun e =>
        ∃ w ∈ (Walk.cons hac r).support, w ∈ e) = Ea ∪ Er := by
      ext e
      simp only [Ea, Er, mem_filter, Walk.support_cons, List.mem_cons,
        mem_union, mem_image, mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨he, ⟨w, hwa | hw, hwe⟩⟩
        · cases hwa; let z := Sym2.Mem.other hwe; have hspec : s(a, z) = e := Sym2.other_spec hwe
          have haz : T.Adj a z := T.mem_edgeSet.1
            (hspec.symm ▸ mem_edgeFinset.1 he)
          by_cases hzc : z = c
          · exact Or.inr ⟨he, c, r.start_mem_support, hspec ▸ hzc ▸ Sym2.mem_mk_right a c⟩
          · exact Or.inl ⟨z, ⟨hzc, haz⟩, hspec⟩
        · exact Or.inr ⟨he, w, hw, hwe⟩
      · rintro (⟨z, ⟨_, haz⟩, rfl⟩ | ⟨he, w, hw, hwe⟩)
        · exact ⟨mem_edgeFinset.2 haz, a, Or.inl rfl, Sym2.mem_mk_left a z⟩
        · exact ⟨he, w, Or.inr hw, hwe⟩
    have hdisj : Disjoint Ea Er := disjoint_left.2 fun e hea her => by
      rcases mem_image.1 hea with ⟨z, hz, rfl⟩; rcases mem_erase.1 hz with ⟨hzc, haz'⟩
      have haz : T.Adj a z := (T.mem_neighborFinset a z).1 haz'
      rcases (mem_filter.1 her).2 with ⟨w, hw, hwe⟩; rcases Sym2.mem_iff.1 hwe with hwa | hwz
      · subst hwa; exact han hw
      · cases hwz; let qz := r.takeUntil z hw; have hqz : qz.IsPath := hp.of_cons.takeUntil hw
        have hpath_az : (Walk.cons hac qz).IsPath :=
          (Walk.cons_isPath_iff hac qz).2
            ⟨hqz, fun ha' => han (r.support_takeUntil_subset_support hw ha')⟩
        have hnot_e : s(z, a) ∉ (Walk.cons hac qz).edges := by
          simp only [Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨fun he => ?_, fun hm => han (r.support_takeUntil_subset_support hw
            (qz.fst_mem_support_of_mem_edges (by rwa [Sym2.eq_swap] at hm)))⟩
          rcases Sym2.eq_iff.1 he with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact T.ne_of_adj hac h2
          · exact hzc h1
        have hcyc : (Walk.cons haz.symm (.cons hac qz)).IsCycle :=
          { edges_nodup := List.nodup_cons.2 ⟨hnot_e, hpath_az.edges_nodup⟩
            ne_nil := by simp
            support_nodup := by
              simpa [Walk.support_cons] using hpath_az.support_nodup }
        exact hT.isAcyclic _ hcyc
    have hEac : Ea.card + 1 = T.degree a := by
      rw [card_image_of_injective _ (fun z₁ z₂ h => by
          rcases Sym2.eq_iff.1 h with ⟨_, h'⟩ | ⟨rfl, rfl⟩; exacts [h', rfl]),
        card_erase_of_mem ((mem_neighborFinset ..).2 hac),
        card_neighborFinset_eq_degree]
      have : 1 ≤ T.degree a := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.2 ⟨c, (mem_neighborFinset ..).2 hac⟩
      omega
    rw [hunion, card_union_of_disjoint hdisj, Walk.length_cons,
      Walk.support_cons, List.toFinset_cons,
      sum_insert (List.mem_toFinset.not.2 han)]
    have hih : Er.card + r.length = ∑ v ∈ r.support.toFinset, T.degree v := ihr hp.of_cons; omega

open Finset in
open SimpleGraph in
/-- **Generalized Hertz weak-local-deficiency and deficiency lower bound (generalizing
Casselgren-Petrosyan Proposition 5.2)**: for every finite tree `T` with `|V(T)| >= 2`, every `k`
satisfying `(k + 1) * (M(T) + 1) + 1 < |F(T)|` yields `def_wloc(T~) >= k + 1`; hence
`(|F(T)| - 2) / (M(T) + 1) <= def_wloc(T~)` and `|F(T)| <= def(T~) + M(T) + 2`. -/
theorem generalizedHertz_weakLocalDef_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (∀ k : ℕ, (k + 1) * (maxPathIncidentEdges T + 1) + 1 < leafCount T →
      k + 1 ≤ weakLocalDef (generalizedHertzGraph T)) ∧
    (leafCount T - 2) / (maxPathIncidentEdges T + 1) ≤
      weakLocalDef (generalizedHertzGraph T) ∧
    leafCount T ≤ deficiency (generalizedHertzGraph T) + maxPathIncidentEdges T + 2 := by
  classical
  have _ := hcard
  let G := generalizedHertzGraph T
  have hdeg0 : G.degree none = leafCount T := by
    rw [← card_neighborFinset_eq_degree, leafCount]; have : G.neighborFinset none =
        (univ.filter fun v : V => T.degree v = 1).image Option.some := by
      ext x; rw [G.mem_neighborFinset]; refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases x with _ | v; exacts [h.elim, mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ v, h⟩, rfl⟩]
      · rcases mem_image.1 h with ⟨v, hv, rfl⟩; exact (mem_filter.1 hv).2
    rw [this, card_image_of_injective _ (Option.some_injective _)]
  have hdeg_some : ∀ w : V, G.degree (some w) =
      T.degree w + if T.degree w = 1 then 1 else 0 := fun w => by
    rw [← card_neighborFinset_eq_degree]
    let base := (T.neighborFinset w).image Option.some; have hbc : base.card = T.degree w := by
      rw [card_image_of_injective _ (Option.some_injective _), card_neighborFinset_eq_degree]
    by_cases hw : T.degree w = 1
    · have heq : G.neighborFinset (some w) = insert none base := by
        ext y; rw [G.mem_neighborFinset]; cases y <;> simp [G, generalizedHertzGraph, base, hw]
      rw [heq, card_insert_of_notMem (by simp [base]), hbc, if_pos hw]
    · have heq : G.neighborFinset (some w) = base := by
        ext y; rw [G.mem_neighborFinset]; cases y <;> simp [G, generalizedHertzGraph, base, hw]
      rw [heq, hbc, if_neg hw, add_zero]
  have hpath_sum : ∀ {u₁ u₂ : V}, u₁ ≠ u₂ → T.degree u₁ = 1 → T.degree u₂ = 1 →
      ∀ (p : T.Walk u₁ u₂), p.IsPath →
        (∑ w ∈ p.support.toFinset, (G.degree (some w) - 1)) ≤ maxPathIncidentEdges T + 1 := by
    intro u₁ u₂ hu_ne hx₁ hx₂ p hp
    have hint_deg : ∀ w ∈ p.support, w ≠ u₁ → w ≠ u₂ → T.degree w ≠ 1 := by
      intro w hw h1 h2 hd1; have hnd : p.support.Nodup := hp.support_nodup
      rcases List.getElem_of_mem hw with ⟨i, hi, rfl⟩
      have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => h1 (by cases h0; cases p <;> rfl)
      have hlen : p.support.length = p.length + 1 := p.length_support
      have hgv : ∀ {x y : V} (q : T.Walk x y) (j : ℕ) (hj : j < q.support.length),
          q.getVert j = q.support[j]'hj := by
        intro x y q
        induction q with
        | nil =>
          intro j hj; simp only [Walk.support_nil, List.length_singleton,
            Nat.lt_one_iff] at hj; subst hj; rfl
        | @cons _ _ _ _ r ihr' =>
          intro j hj; cases j with
          | zero => rfl
          | succ j' => exact ihr' j' (by simpa using hj)
      have hilt : i + 1 < p.support.length := by
        by_contra hge; have hie : i = p.length := by omega
        have hlast : p.getVert p.length = u₂ := p.getVert_length
        rw [hgv p p.length (by omega)] at hlast
        exact h2 (by simp only [hie] at hlast ⊢; exact hlast)
      have hadj1 : T.Adj (p.support[i - 1]'(by omega)) (p.support[i]'hi) := by
        rw [← hgv p (i - 1) (by omega), ← hgv p i hi, show i = (i - 1) + 1 by omega]
        exact p.adj_getVert_succ (by omega)
      have hadj2 : T.Adj (p.support[i]'hi) (p.support[i + 1]'hilt) := by
        rw [← hgv p i hi, ← hgv p (i + 1) hilt]; exact p.adj_getVert_succ (by omega)
      have hne12 : p.support[i - 1]'(by omega) ≠ p.support[i + 1]'hilt := fun h =>
        (by omega : i - 1 ≠ i + 1) ((List.Nodup.getElem_inj_iff hnd).1 h)
      have hc2 : ({p.support[i - 1]'(by omega), p.support[i + 1]'hilt} : Finset V).card ≤
          T.degree (p.support[i]'hi) := by
        rw [← card_neighborFinset_eq_degree]; refine Finset.card_le_card fun z hz => ?_
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        · exact (mem_neighborFinset ..).2 ((hadj1)).symm
        · exact (mem_neighborFinset ..).2 hadj2
      rw [card_pair hne12] at hc2; omega
    have hpos : ∀ w ∈ p.support.toFinset, 1 ≤ G.degree (some w) := fun w _ => by
      rw [hdeg_some w]; by_cases h1 : T.degree w = 1
      · omega
      · rcases hT.connected w u₁ with ⟨qw⟩; cases qw with
        | nil => exact absurd hx₁ h1
        | @cons _ z _ hwz _ =>
          have : 1 ≤ T.degree w := by
            rw [← card_neighborFinset_eq_degree]
            exact card_pos.2 ⟨z, (mem_neighborFinset ..).2 hwz⟩
          omega
    have hleaf_f : (p.support.toFinset.filter fun w => T.degree w = 1) = {u₁, u₂} := by
      ext w; simp only [mem_filter, List.mem_toFinset, mem_insert, mem_singleton]
      exact ⟨fun ⟨hw, hd⟩ => Classical.byContradiction fun hno =>
          hint_deg w hw (fun e => hno (Or.inl e)) (fun e => hno (Or.inr e)) hd,
        fun h => h.elim (fun e => e.symm ▸ ⟨p.start_mem_support, hx₁⟩)
          (fun e => e.symm ▸ ⟨p.end_mem_support, hx₂⟩)⟩
    have hsum_add : (∑ w ∈ p.support.toFinset, (G.degree (some w) - 1)) +
        p.support.toFinset.card = (∑ w ∈ p.support.toFinset, T.degree w) + 2 := by
      refine Eq.trans (show _ = ∑ w ∈ p.support.toFinset, (G.degree (some w) - 1 + 1) from by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]) ?_
      refine Eq.trans (show _ = ∑ w ∈ p.support.toFinset, G.degree (some w) from sum_congr rfl fun
        w hw => Nat.sub_add_cancel (hpos w hw)) ?_
      simp_rw [hdeg_some]; rw [sum_add_distrib]; simp [Finset.sum_boole, hleaf_f, card_pair hu_ne]
    have hcard_sup : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
    have hinc := h_11 T hT p hp
    have hM_le : (T.edgeFinset.filter fun e => ∃ w ∈ p.support, w ∈ e).card ≤
        maxPathIncidentEdges T :=
      le_csSup ⟨T.edgeFinset.card, fun _ ⟨_, _, _, _, hm⟩ => hm ▸ Finset.card_filter_le _ _⟩
        ⟨u₁, u₂, p, hp, rfl⟩
    omega
  have hmain : ∀ k : ℕ, (k + 1) * (maxPathIncidentEdges T + 1) + 1 < leafCount T →
      k + 1 ≤ weakLocalDef G := by
    intro k hlt; by_contra hle; rcases h_10 G with ⟨f, hf, hfw⟩
    have hfw' : ∀ x : Option V, SetWeakLocalDefLe (incidentColors G f x) k :=
      fun x a ha b hb z haz hzb => by
        rcases hfw x a ha b hb z haz (by omega) with ⟨c, hc, h1, h2⟩; exact ⟨c, hc, h1, by omega⟩
    let S0 := incidentColorFinset G f none
    have hS0c : S0.card = leafCount T := by rw [card_icf G hf, hdeg0]
    have hne : S0.Nonempty := card_pos.1 (by omega)
    rcases (h_40 G f none _).1 (S0.min'_mem hne) with ⟨x₁, hx₁, hmin⟩
    rcases (h_40 G f none _).1 (S0.max'_mem hne) with ⟨x₂, hx₂, hmax⟩
    obtain ⟨u₁, rfl⟩ : ∃ u, x₁ = some u := by
      cases x₁ <;> simp [G, generalizedHertzGraph] at hx₁ ⊢
    obtain ⟨u₂, rfl⟩ : ∃ u, x₂ = some u := by
      cases x₂ <;> simp [G, generalizedHertzGraph] at hx₂ ⊢
    have hgap : (leafCount T : ℤ) - 1 ≤ f s(none, some u₂) - f s(none, some u₁) := by
      rw [hmin, hmax]
      have hc := card_le_card (show S0 ⊆ Finset.Icc (S0.min' hne) (S0.max' hne) from
        fun c hc => mem_Icc.2 ⟨S0.min'_le c hc, S0.le_max' c hc⟩)
      rw [Int.card_Icc, hS0c] at hc; have := S0.min'_le _ (S0.max'_mem hne); omega
    have hu_ne : u₁ ≠ u₂ := fun h => by subst h; omega
    rcases (hT.connected u₁ u₂).exists_isPath with ⟨p, hp⟩
    have hvspan : ∀ (w : V) (y₁ y₂ : Option V), G.Adj (some w) y₁ → G.Adj (some w) y₂ →
        f s(some w, y₂) - f s(some w, y₁) ≤
          ((k : ℤ) + 1) * ((G.degree (some w) - 1 : ℕ) : ℤ) := by
      intro w y₁ y₂ h₁ h₂
      have hset : (incidentColorFinset G f (some w) : Set ℤ) = incidentColors G f (some w) := by
        ext c; exact h_40 G f (some w) c
      have hs := h_07 (hset.symm ▸ hfw' (some w))
        ((h_40 G f (some w) _).2 ⟨y₁, h₁, rfl⟩)
        ((h_40 G f (some w) _).2 ⟨y₂, h₂, rfl⟩)
      rw [card_icf G hf (some w)] at hs; have hdp : 1 ≤ G.degree (some w) := by
        rw [← card_neighborFinset_eq_degree]
        exact card_pos.2 ⟨y₁, (mem_neighborFinset ..).2 h₁⟩
      rwa [Nat.cast_sub hdp, Nat.cast_one]
    have htele : ∀ {a b : V} (q : T.Walk a b), q.IsPath → ∀ (prev : Option V),
        G.Adj (some a) prev → G.Adj (some b) none →
        f s(some b, none) - f s(some a, prev) ≤ ((k : ℤ) + 1) *
          ((∑ w ∈ q.support.toFinset, (G.degree (some w) - 1) : ℕ) : ℤ) := by
      intro a b q
      induction q with
      | @nil a => intro _ prev hp' hb'; simpa using hvspan a prev none hp' hb'
      | @cons a c b hac r ihr =>
        intro hqr prev hp' hb'
        have han : a ∉ r.support := ((Walk.cons_isPath_iff hac r).1 hqr).2
        have hstep := hvspan a prev (some c) hp' hac
        have hrest := ihr hqr.of_cons (some a) hac.symm hb'
        have heq : f s(some c, some a) = f s(some a, some c) := congrArg f Sym2.eq_swap
        simp only [Walk.support_cons, List.toFinset_cons,
          sum_insert (List.mem_toFinset.not.2 han), Nat.cast_add]
        linarith
    have htel := htele p hp none hx₁ hx₂; have hps := hpath_sum hu_ne hx₁ hx₂ p hp
    have e1 : f s(none, some u₁) = f s(some u₁, none) := congrArg f Sym2.eq_swap
    have e2 : f s(none, some u₂) = f s(some u₂, none) := congrArg f Sym2.eq_swap
    have hmul : ((k : ℤ) + 1) * ((∑ w ∈ p.support.toFinset, (G.degree (some w) - 1) : ℕ) : ℤ) ≤
        ((k : ℤ) + 1) * ((maxPathIncidentEdges T : ℤ) + 1) := by
      have : ((∑ w ∈ p.support.toFinset, (G.degree (some w) - 1) : ℕ) : ℤ) ≤
          (maxPathIncidentEdges T : ℤ) + 1 := by exact_mod_cast hps
      exact mul_le_mul_of_nonneg_left this (by omega)
    have hlt' : ((k : ℤ) + 1) * ((maxPathIncidentEdges T : ℤ) + 1) + 1 < (leafCount T : ℤ) := by
      exact_mod_cast hlt
    linarith
  have hquot : (leafCount T - 2) / (maxPathIncidentEdges T + 1) ≤ weakLocalDef G := by
    set m := (leafCount T - 2) / (maxPathIncidentEdges T + 1)
    by_cases hm : m = 0
    · simp [hm]
    · have hmul : m * (maxPathIncidentEdges T + 1) ≤ leafCount T - 2 := Nat.div_mul_le_self _ _
      have hlt : ((m - 1) + 1) * (maxPathIncidentEdges T + 1) + 1 < leafCount T := by
        have hmp : 1 ≤ m := Nat.pos_of_ne_zero hm; have hm1 : m - 1 + 1 = m := by omega
        have _ : 1 ≤ m * (maxPathIncidentEdges T + 1) := Nat.mul_pos hmp (by omega); rw [hm1]; omega
      have := hmain (m - 1) hlt; omega
  have hdef : leafCount T ≤ deficiency G + maxPathIncidentEdges T + 2 := by
    by_cases hL : leafCount T ≤ maxPathIncidentEdges T + 2
    · omega
    · rcases h_12 G with ⟨f, hf, hfd⟩; let S0 := incidentColorFinset G f none
      have hS0c : S0.card = leafCount T := by rw [card_icf G hf, hdeg0]
      have hne : S0.Nonempty := card_pos.1 (by omega)
      rcases (h_40 G f none _).1 (S0.min'_mem hne) with ⟨x₁, hx₁, hmin⟩
      rcases (h_40 G f none _).1 (S0.max'_mem hne) with ⟨x₂, hx₂, hmax⟩
      obtain ⟨u₁, rfl⟩ : ∃ u, x₁ = some u := by
        cases x₁ <;> simp [G, generalizedHertzGraph] at hx₁ ⊢
      obtain ⟨u₂, rfl⟩ : ∃ u, x₂ = some u := by
        cases x₂ <;> simp [G, generalizedHertzGraph] at hx₂ ⊢
      have hdef0 : (S0.max' hne - S0.min' hne + 1).toNat - leafCount T =
          finsetLocalDef S0 := by simp [finsetLocalDef, hne, hS0c]
      have hu_ne : u₁ ≠ u₂ := fun h => by
        cases h; have he : S0.max' hne = S0.min' hne := hmax.symm.trans hmin
        have hsub : S0 ⊆ {S0.min' hne} := fun c hc =>
          mem_singleton.2 (le_antisymm (he ▸ S0.le_max' c hc) (S0.min'_le c hc))
        have hc1 := card_le_card hsub; rw [hS0c, card_singleton] at hc1; omega
      rcases (hT.connected u₁ u₂).exists_isPath with ⟨p, hp⟩
      have hvsp : ∀ (w : V) (y₁ y₂ : Option V), G.Adj (some w) y₁ → G.Adj (some w) y₂ →
          f s(some w, y₂) - f s(some w, y₁) ≤
            ((G.degree (some w) - 1 +
              finsetLocalDef (incidentColorFinset G f (some w)) : ℕ) : ℤ) := by
        intro w y₁ y₂ h₁ h₂; let A := incidentColorFinset G f (some w)
        have h1A := (h_40 G f (some w) _).2 ⟨y₁, h₁, rfl⟩
        have h2A := (h_40 G f (some w) _).2 ⟨y₂, h₂, rfl⟩; have hneA : A.Nonempty := ⟨_, h1A⟩
        have hge : A.max' hneA - A.min' hneA + 1 - A.card ≤ (finsetLocalDef A : ℤ) := by
          rw [finsetLocalDef, dif_pos hneA]; omega
        have _ : 1 ≤ G.degree (some w) := G.card_neighborFinset_eq_degree (some w) ▸
            card_pos.2 ⟨y₁, (G.mem_neighborFinset ..).2 h₁⟩
        rw [card_icf G hf (some w)] at hge; have _ := A.min'_le _ h1A; have _ := A.le_max' _ h2A
        have _ : ((G.degree (some w) - 1 : ℕ) : ℤ) = (G.degree (some w) : ℤ) - 1 := by omega
        push_cast; linarith
      have htel : ∀ {a b : V} (q : T.Walk a b), q.IsPath → ∀ prev,
          G.Adj (some a) prev → G.Adj (some b) none →
          f s(some b, none) - f s(some a, prev) ≤
            ((∑ w ∈ q.support.toFinset, (G.degree (some w) - 1) + ∑ w ∈ q.support.toFinset,
                finsetLocalDef (incidentColorFinset G f (some w)) : ℕ) : ℤ) := by
        intro a b q
        induction q with
        | @nil a => intro _ prev hp' hb'; simpa using hvsp a prev none hp' hb'
        | @cons a c b hac r ihr =>
          intro hqr prev hp' hb'
          have han : a ∉ r.support := ((Walk.cons_isPath_iff hac r).1 hqr).2
          have hstep := hvsp a prev (some c) hp' hac
          have hrest := ihr hqr.of_cons (some a) hac.symm hb'
          have heq : f s(some c, some a) = f s(some a, some c) := congrArg f Sym2.eq_swap
          simp only [Walk.support_cons, List.toFinset_cons,
            sum_insert (List.mem_toFinset.not.2 han), Nat.cast_add] at hstep hrest ⊢
          omega
      have ht := htel p hp none hx₁ hx₂
      have hsub_def : finsetLocalDef S0 + ∑ w ∈ p.support.toFinset,
          finsetLocalDef (incidentColorFinset G f (some w)) ≤ deficiency G := by
        rw [← hfd]; let S : Finset (Option V) := insert none (p.support.toFinset.image Option.some)
        have hS : ∑ x ∈ S, finsetLocalDef (incidentColorFinset G f x) =
            finsetLocalDef S0 + ∑ w ∈ p.support.toFinset,
              finsetLocalDef (incidentColorFinset G f (some w)) := by
          rw [sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => (Option.some_injective _) h)]
        rw [← hS]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hps := hpath_sum hu_ne hx₁ hx₂ p hp
      have e1 : f s(none, some u₁) = f s(some u₁, none) := congrArg f Sym2.eq_swap
      have e2 : f s(none, some u₂) = f s(some u₂, none) := congrArg f Sym2.eq_swap
      have hge := S0.min'_le _ (S0.max'_mem hne)
      have hc := card_le_card (show S0 ⊆ Finset.Icc (S0.min' hne) (S0.max' hne) from
        fun c hc => mem_Icc.2 ⟨S0.min'_le c hc, S0.le_max' c hc⟩)
      rw [Int.card_Icc, hS0c] at hc; omega
  exact ⟨hmain, hquot, hdef⟩
private noncomputable def h_62 {V : Type*} [Fintype V] (T : SimpleGraph V) (p v : V) :
  Finset V :=
  by classical exact Finset.univ.filter fun x => ∃ q : T.Walk v x, q.IsPath ∧ p ∉ q.support

open Finset in
open SimpleGraph in
/-- **Sharp universal extremal tree barrier (`|F(T)|^6 <= 3^(M(T) + 4)`)**: for every finite tree
`T` on at least `2` vertices, the leaf count `|F(T)|` and maximum path-incident edge count `M(T)`
satisfy `leafCount T ^ 6 <= 3 ^ (maxPathIncidentEdges T + 4)`, proving that the generalized Hertz
lower bound `(|F(T)| - 2) / (M(T) + 1)` achieves at most `O(|F(T)| / log |F(T)|)` over all trees
and is matched up to a constant factor by balanced ternary trees `T_{3, h}`. -/
theorem tree_leafCount_extremal_barrier {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    leafCount T ^ 6 ≤ 3 ^ (maxPathIncidentEdges T + 4) := by
  classical
  let L := leafCount T
  by_cases hL2 : L ≤ 2
  · refine le_trans (show _ ≤ 2 ^ 6 from Nat.pow_le_pow_left hL2 6) ?_
    refine le_trans (show _ ≤ 3 ^ 4 from by omega) ?_
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · have hL3 : 3 ≤ L := by omega
    let B : V → V → Finset V := h_62 T
    let W : V → V → ℕ := fun p v => ((B p v).filter fun x => T.degree x = 1).card
    have hmemB : ∀ {p v x : V}, x ∈ B p v ↔ ∃ q : T.Walk v x, q.IsPath ∧ p ∉ q.support := by
      intro p v x; simp [B, h_62]
    have hnotp : ∀ p v : V, p ∉ B p v := fun p v h => by
      rcases (hmemB.1 h) with ⟨q, _, hnp⟩; exact hnp q.end_mem_support
    have hselfB : ∀ {p v : V}, T.Adj p v → v ∈ B p v := fun {p v} hpv =>
      hmemB.2 ⟨.nil, .nil, by simp [(T.ne_of_adj hpv)]⟩
    have hdisj_edge : ∀ {p v : V}, T.Adj p v → Disjoint (B p v) (B v p) :=
      fun {p v} hpv => disjoint_left.2 fun x h1 h2 => by
        rcases hmemB.1 h1 with ⟨q₁, hq₁, hnp⟩; rcases hmemB.1 h2 with ⟨q₂, hq₂, hnv⟩
        have h1' : (Walk.cons hpv q₁).IsPath :=
          (Walk.cons_isPath_iff hpv q₁).2 ⟨hq₁, hnp⟩
        have hne : Walk.cons hpv q₁ ≠ q₂ := fun heq =>
          hnv (heq ▸ List.mem_cons_of_mem p q₁.start_mem_support)
        exact hne ((hT.existsUnique_path p x).unique h1' hq₂)
    have hcov_edge : ∀ {p v : V}, T.Adj p v → ∀ x : V, x ∈ B p v ∨ x ∈ B v p :=
      fun {p v} hpv x => by
        rcases (hT.connected v x).exists_isPath with ⟨q, hq⟩; by_cases hpx : p ∈ q.support
        · right; let q' := q.dropUntil p hpx; exact hmemB.2 ⟨q', hq.dropUntil hpx, fun hv => by
            let hpre := q.takeUntil p hpx
            have hsplit : q = hpre.append q' := (q.take_spec hpx).symm
            have hnd : q.support.Nodup := hq.support_nodup
            rw [hsplit, Walk.support_append] at hnd
            have htail : v ∈ q'.support.tail := by
              cases hq' : q' with
              | nil => rw [hq'] at hv; exact (T.ne_of_adj hpv (List.mem_singleton.1 hv).symm).elim
              | @cons _ d _ _ s =>
                rw [hq', Walk.support_cons, List.mem_cons] at hv
                exact hv.resolve_left (T.ne_of_adj hpv).symm
            exact (List.nodup_append.1 hnd).2.2 v hpre.start_mem_support v htail rfl⟩
        · exact Or.inl (hmemB.2 ⟨q, hq, hpx⟩)
    have hW_edge : ∀ {p v : V}, T.Adj p v → W p v + W v p = L := fun {p v} hpv => by
      have hunion : B p v ∪ B v p = univ := by
        ext x; simp [hcov_edge hpv x]
      dsimp [W, L, leafCount]
      rw [← card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj_edge hpv))]
      congr 1; ext x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.elim And.right And.right,
        fun hd => (hcov_edge hpv x).imp (fun h => ⟨h, hd⟩) (fun h => ⟨h, hd⟩)⟩
    have hsub_step : ∀ {p v z : V}, T.Adj p v → T.Adj v z → z ≠ p →
        B v z ⊆ (B p v).erase v := fun {p v z} hpv hvz hzp x hx => by
      rcases hmemB.1 hx with ⟨q, hq, hnv⟩
      refine mem_erase.2 ⟨fun hxv => hnv (hxv ▸ q.end_mem_support), ?_⟩
      refine hmemB.2 ⟨.cons hvz q, (Walk.cons_isPath_iff hvz q).2 ⟨hq, hnv⟩, ?_⟩
      simp only [Walk.support_cons, List.mem_cons, not_or]
      refine ⟨T.ne_of_adj hpv, fun hpq => ?_⟩
      let qp := q.takeUntil p hpq; have hvp : (Walk.cons hvz qp).IsPath :=
        (Walk.cons_isPath_iff hvz qp).2
          ⟨hq.takeUntil hpq, fun hv' => hnv (q.support_takeUntil_subset_support hpq hv')⟩
      have hne_e : s(p, v) ∉ (Walk.cons hvz qp).edges := by
        simp only [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨fun he => ?_, fun hm => hnv (q.support_takeUntil_subset_support hpq
          (qp.fst_mem_support_of_mem_edges (by rwa [Sym2.eq_swap] at hm)))⟩
        rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact T.ne_of_adj hpv h1
        · exact hzp h2.symm
      have hcyc : (Walk.cons hpv (Walk.cons hvz qp)).IsCycle :=
        { edges_nodup := List.nodup_cons.2 ⟨hne_e, hvp.edges_nodup⟩
          ne_nil := by simp
          support_nodup := by simpa [Walk.support_cons] using hvp.support_nodup }
      exact hT.isAcyclic _ hcyc
    have hdisj_nbr : ∀ {v z₁ z₂ : V}, T.Adj v z₁ → T.Adj v z₂ → z₁ ≠ z₂ →
        Disjoint (B v z₁) (B v z₂) := fun {v z₁ z₂} h₁ h₂ hne =>
      disjoint_left.2 fun x hx₁ hx₂ => by
        rcases hmemB.1 hx₁ with ⟨q₁, hq₁, hnv₁⟩; rcases hmemB.1 hx₂ with ⟨q₂, hq₂, hnv₂⟩
        have p₁ : (Walk.cons h₁ q₁).IsPath :=
          (Walk.cons_isPath_iff h₁ q₁).2 ⟨hq₁, hnv₁⟩
        have p₂ : (Walk.cons h₂ q₂).IsPath :=
          (Walk.cons_isPath_iff h₂ q₂).2 ⟨hq₂, hnv₂⟩
        have heq := (hT.existsUnique_path v x).unique p₁ p₂
        exact hne (by simpa using congrArg (fun w => w.getVert 1) heq)
    have hdecomp_edge : ∀ {p v : V}, T.Adj p v →
        (B p v).erase v = ((T.neighborFinset v).erase p).biUnion (B v) := fun {p v} hpv => by
      ext x; simp only [mem_erase, mem_biUnion, mem_neighborFinset]; constructor
      · rintro ⟨hxv, hx⟩
        rcases hmemB.1 hx with ⟨q, hq, hnp⟩; cases q with
        | nil => exact (hxv rfl).elim
        | @cons _ z _ hvz r =>
          have hnv : v ∉ r.support := ((Walk.cons_isPath_iff hvz r).1 hq).2
          have hzp : z ≠ p := fun h => hnp (h ▸ List.mem_cons_of_mem v r.start_mem_support)
          exact ⟨z, ⟨hzp, hvz⟩, hmemB.2 ⟨r, hq.of_cons, hnv⟩⟩
      · rintro ⟨z, ⟨hzp, hvz⟩, hx⟩
        exact mem_erase.1 (hsub_step hpv hvz hzp hx)
    have hdecomp_root : ∀ r : V, univ.erase r = (T.neighborFinset r).biUnion (B r) := fun r => by
        ext x
        simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_neighborFinset]
        constructor
        · intro hxr; rcases (hT.connected r x).exists_isPath with ⟨q, hq⟩; cases q with
          | nil => exact (hxr rfl).elim
          | @cons _ z _ hrz s =>
            exact ⟨z, hrz, hmemB.2 ⟨s, hq.of_cons,
              ((Walk.cons_isPath_iff hrz s).1 hq).2⟩⟩
        · rintro ⟨z, _, hx⟩
          exact fun hxr => hnotp r z (hxr ▸ hx)
    have hheavy : ∀ (m : ℕ) {p v : V}, (B p v).card ≤ m → T.Adj p v →
        ∃ (x : V) (q : T.Walk v x), q.IsPath ∧ p ∉ q.support ∧
          W p v ^ 3 ≤ 3 ^ (∑ w ∈ q.support.toFinset, (T.degree w - 1)) := by
      intro m
      induction m with
      | zero =>
        intro p v hm hpv; exact absurd (card_pos.2 ⟨v, hselfB hpv⟩) (by omega)
      | succ m ih =>
        intro p v hm hpv; let C := (T.neighborFinset v).erase p
        have hCc : C.card = T.degree v - 1 := by
          rw [card_erase_of_mem ((mem_neighborFinset ..).2 hpv.symm), card_neighborFinset_eq_degree]
        by_cases hC : C.Nonempty
        · have hc1 : 1 ≤ C.card := card_pos.2 hC
          have hdv : T.degree v ≠ 1 := by omega
          have hWsum : W p v = ∑ z ∈ C, W v z := by
            have hv_nf : W p v = (((B p v).erase v).filter fun x => T.degree x = 1).card := by
              dsimp [W]; congr 1; ext x; simp only [mem_filter, mem_erase]
              exact ⟨fun ⟨hx, hd⟩ => ⟨⟨fun e => hdv (e ▸ hd), hx⟩, hd⟩,
                fun ⟨⟨_, hx⟩, hd⟩ => ⟨hx, hd⟩⟩
            rw [hv_nf, hdecomp_edge hpv, Finset.filter_biUnion, Finset.card_biUnion]
            intro z₁ hz₁ z₂ hz₂ hne; exact Finset.disjoint_filter_filter (hdisj_nbr
              ((mem_neighborFinset ..).1 (mem_erase.1 hz₁).2)
              ((mem_neighborFinset ..).1 (mem_erase.1 hz₂).2) hne)
          rcases Finset.exists_max_image C (W v) hC with ⟨z, hzC, hzmax⟩
          have hzp : z ≠ p := (mem_erase.1 hzC).1; have hvz : T.Adj v z :=
            (mem_neighborFinset ..).1 (mem_erase.1 hzC).2
          have hWle : W p v ≤ C.card * W v z := by
            rw [hWsum]
            calc ∑ z' ∈ C, W v z' ≤ ∑ _ ∈ C, W v z := sum_le_sum fun z' hz' => hzmax z' hz'
              _ = C.card * W v z := by rw [sum_const, smul_eq_mul]
          have hcard_lt : (B v z).card ≤ m := by
            have h1 := card_le_card (hsub_step hpv hvz hzp)
            rw [card_erase_of_mem (hselfB hpv)] at h1; omega
          rcases ih hcard_lt hvz with ⟨x, q', hq', hnv, hpow⟩
          refine ⟨x, .cons hvz q', (Walk.cons_isPath_iff hvz q').2 ⟨hq', hnv⟩, ?_, ?_⟩
          · simp only [Walk.support_cons, List.mem_cons, not_or]
            refine ⟨T.ne_of_adj hpv, fun hpq => ?_⟩
            have hpB : p ∈ B v z := hmemB.2 ⟨q'.takeUntil p hpq, hq'.takeUntil hpq,
              fun hv' => hnv (q'.support_takeUntil_subset_support hpq hv')⟩
            exact hnotp p v (mem_erase.1 (hsub_step hpv hvz hzp hpB)).2
          · simp only [Walk.support_cons, List.toFinset_cons,
              sum_insert (List.mem_toFinset.not.2 hnv)]
            calc W p v ^ 3 ≤ (C.card * W v z) ^ 3 := Nat.pow_le_pow_left hWle 3
              _ = C.card ^ 3 * W v z ^ 3 := mul_pow ..
              _ ≤ 3 ^ C.card * 3 ^ (∑ w ∈ q'.support.toFinset, (T.degree w - 1)) :=
                  Nat.mul_le_mul (h_72 C.card hc1) hpow
              _ = 3 ^ (T.degree v - 1 + ∑ w ∈ q'.support.toFinset, (T.degree w - 1)) := by
                  rw [← pow_add, hCc]
        · have hCe : C = ∅ := Finset.not_nonempty_iff_eq_empty.1 hC
          have hBe : (B p v).erase v = ∅ := by
            rw [hdecomp_edge hpv]; change C.biUnion _ = ∅; simp [hCe]
          have hBsub : B p v ⊆ {v} := fun x hx => mem_singleton.2
            (Classical.byContradiction fun hne =>
              Finset.notMem_empty x (hBe ▸ mem_erase.2 ⟨hne, hx⟩))
          have hW1 : W p v ≤ 1 :=
            (Finset.card_filter_le _ _).trans ((card_le_card hBsub).trans (by simp))
          exact ⟨v, .nil, .nil, by simp [T.ne_of_adj hpv],
            (Nat.pow_le_pow_left hW1 3).trans (by simpa using Nat.one_le_pow _ 3 (by omega))⟩
    have hcentroid : ∃ r : V, ∀ u ∈ T.neighborFinset r, 2 * W r u ≤ L := by
      have hdesc : ∀ (m : ℕ) {p v : V}, (B p v).card ≤ m → T.Adj p v → L < 2 * W p v →
          ∃ r : V, ∀ u ∈ T.neighborFinset r, 2 * W r u ≤ L := by
        intro m
        induction m with
        | zero =>
          intro p v hm hpv _; exact absurd (card_pos.2 ⟨v, hselfB hpv⟩) (by omega)
        | succ m ih =>
          intro p v hm hpv hbig; by_cases hall : ∀ u ∈ T.neighborFinset v, 2 * W v u ≤ L
          · exact ⟨v, hall⟩
          · have hex : ∃ u ∈ T.neighborFinset v, L < 2 * W v u := by
              by_contra hno; exact hall fun u hu => le_of_not_gt fun h => hno ⟨u, hu, h⟩
            rcases hex with ⟨u, hu, hubig⟩
            have hvu : T.Adj v u := (mem_neighborFinset ..).1 hu
            have hup : u ≠ p := fun h => by subst h; have := hW_edge hpv; omega
            have hlt : (B v u).card ≤ m := by
              have h1 := card_le_card (hsub_step hpv hvu hup)
              rw [card_erase_of_mem (hselfB hpv)] at h1; omega
            exact ih hlt hvu hubig
      rcases card_pos.1 (by simp; omega : 0 < (univ : Finset V).card) with ⟨v₀, _⟩
      by_cases hall : ∀ u ∈ T.neighborFinset v₀, 2 * W v₀ u ≤ L
      · exact ⟨v₀, hall⟩
      · have hex : ∃ u ∈ T.neighborFinset v₀, L < 2 * W v₀ u := by
          by_contra hno; exact hall fun u hu => le_of_not_gt fun h => hno ⟨u, hu, h⟩
        rcases hex with ⟨u, hu, hubig⟩; exact hdesc (Fintype.card V) (Finset.card_le_univ _)
          ((mem_neighborFinset ..).1 hu) hubig
    rcases hcentroid with ⟨r, hcent⟩; let d := T.degree r; have hd2 : 2 ≤ d := by
      by_contra hlt; rcases (by omega : d = 0 ∨ d = 1) with hd0 | hd1
      · have hne : (univ.erase r : Finset V).Nonempty :=
          card_pos.1 (by rw [card_erase_of_mem (mem_univ r)]; simp; omega)
        rcases hne with ⟨x, hx⟩; rcases (hT.connected r x).exists_isPath with ⟨q, _⟩; cases q with
        | nil => exact (mem_erase.1 hx).1 rfl
        | @cons _ z _ hrz _ =>
          have : 1 ≤ d := by
            dsimp [d]; rw [← card_neighborFinset_eq_degree]
            exact card_pos.2 ⟨z, (mem_neighborFinset ..).2 hrz⟩
          omega
      · have hc1 : (T.neighborFinset r).card = 1 := by
          rwa [card_neighborFinset_eq_degree]
        rcases Finset.card_eq_one.1 hc1 with ⟨u, hu⟩
        have hru : T.Adj r u := (mem_neighborFinset ..).1 (by simp [hu])
        have hWr : W u r = 1 := by
          have hBr : B u r = {r} := by
            refine Finset.Subset.antisymm (fun x hx => mem_singleton.2
              (Classical.byContradiction fun hne => ?_))
              (Finset.singleton_subset_iff.2 (hselfB hru.symm))
            have := hdecomp_edge hru.symm; have hmem : x ∈ (B u r).erase r := mem_erase.2 ⟨hne, hx⟩
            rw [this, hu] at hmem; simp at hmem
          dsimp only [W]; rw [hBr, filter_singleton, if_pos hd1, card_singleton]
        have h1 := hW_edge hru; have h2 := hcent u (by simp [hu]); omega
    have hLsum : L = ∑ u ∈ T.neighborFinset r, W r u := by
      have hr_nf : L = ((univ.erase r).filter fun x => T.degree x = 1).card := by
        dsimp [L, leafCount]; congr 1; ext x; simp only [mem_filter, mem_univ, true_and, mem_erase]
        exact ⟨fun hd => ⟨⟨fun e => by subst e; change d = 1 at hd; omega, trivial⟩, hd⟩,
          fun ⟨_, hd⟩ => hd⟩
      rw [hr_nf, hdecomp_root r, Finset.filter_biUnion, Finset.card_biUnion]
      intro z₁ hz₁ z₂ hz₂ hne; exact Finset.disjoint_filter_filter (hdisj_nbr
        ((mem_neighborFinset ..).1 hz₁)
          ((mem_neighborFinset ..).1 hz₂) hne)
    have hNne : (T.neighborFinset r).Nonempty := card_pos.1
      (by rw [card_neighborFinset_eq_degree]; exact lt_of_lt_of_le (by omega) hd2)
    rcases Finset.exists_max_image (T.neighborFinset r) (W r) hNne with ⟨u₁, hu₁, hmax₁⟩
    have hN2ne : ((T.neighborFinset r).erase u₁).Nonempty := card_pos.1 (by
      rw [card_erase_of_mem hu₁, card_neighborFinset_eq_degree]; omega)
    rcases Finset.exists_max_image ((T.neighborFinset r).erase u₁) (W r) hN2ne with ⟨u₂, hu₂, hmax₂⟩
    have hu₂₁ : u₂ ≠ u₁ := (mem_erase.1 hu₂).1
    have hru₁ : T.Adj r u₁ := (mem_neighborFinset ..).1 hu₁
    have hru₂ : T.Adj r u₂ := (mem_neighborFinset ..).1 (mem_erase.1 hu₂).2
    have hLd1 : L ≤ d * W r u₁ := by
      rw [hLsum]
      calc ∑ u ∈ T.neighborFinset r, W r u ≤ ∑ _ ∈ T.neighborFinset r, W r u₁ :=
            sum_le_sum fun u hu => hmax₁ u hu
        _ = d * W r u₁ := by
            rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
    have hLd2 : L ≤ W r u₁ + (d - 1) * W r u₂ := by
      rw [hLsum, ← Finset.add_sum_erase _ _ hu₁]; refine Nat.add_le_add_left ?_ _
      calc ∑ u ∈ (T.neighborFinset r).erase u₁, W r u
          ≤ ∑ _ ∈ (T.neighborFinset r).erase u₁, W r u₂ := sum_le_sum fun u hu => hmax₂ u hu
        _ = (d - 1) * W r u₂ := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem hu₁, card_neighborFinset_eq_degree]
    have hcent₁ : 2 * W r u₁ ≤ L := hcent u₁ hu₁; have hLsq : L ^ 2 ≤ d ^ 2 * W r u₁ * W r u₂ := by
      have hquad : (d - 1) * L ^ 2 ≤ (d - 1) * (d ^ 2 * W r u₁ * W r u₂) := by
        have h1 : d * W r u₁ ≤ (d - 1) * L := by
          have : 2 * (d * W r u₁) ≤ 2 * ((d - 1) * L) := by
            calc 2 * (d * W r u₁) = d * (2 * W r u₁) := by ring
              _ ≤ d * L := Nat.mul_le_mul_left d hcent₁
              _ ≤ 2 * ((d - 1) * L) := by
                  have : d ≤ 2 * (d - 1) := by omega
                  calc d * L ≤ 2 * (d - 1) * L := Nat.mul_le_mul_right L this
                    _ = 2 * ((d - 1) * L) := by ring
          omega
        have h2 : 0 ≤ ((d : ℤ) * W r u₁ - L) * ((d - 1 : ℕ) * (L : ℤ) - d * W r u₁) :=
          mul_nonneg (by
              have : (L : ℤ) ≤ d * W r u₁ := by exact_mod_cast hLd1
              omega)
            (by have : (d : ℤ) * W r u₁ ≤ (d - 1 : ℕ) * (L : ℤ) := by exact_mod_cast h1
                omega)
        have h3 : (L : ℤ) - W r u₁ ≤ (d - 1 : ℕ) * (W r u₂ : ℤ) := by
          have : (L : ℤ) ≤ W r u₁ + (d - 1 : ℕ) * (W r u₂ : ℤ) := by exact_mod_cast hLd2
          omega
        have h4 : ((d - 1 : ℕ) : ℤ) * (L : ℤ) ^ 2 ≤
            (d - 1 : ℕ) * ((d : ℤ) ^ 2 * W r u₁ * W r u₂) := by
          have hmul : (d : ℤ) ^ 2 * W r u₁ * (L - W r u₁) ≤
              (d : ℤ) ^ 2 * W r u₁ * ((d - 1 : ℕ) * (W r u₂ : ℤ)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg _) (Int.natCast_nonneg _))
          have hd1_eq : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
          rw [hd1_eq] at h2 hmul ⊢
          have e1 : ((d : ℤ) * W r u₁ - L) * ((d - 1) * L - d * W r u₁) =
              (d : ℤ) ^ 2 * W r u₁ * (L - W r u₁) - (d - 1) * L ^ 2 := by ring
          have e2 : (d : ℤ) ^ 2 * W r u₁ * ((d - 1) * W r u₂) =
              (d - 1) * ((d : ℤ) ^ 2 * W r u₁ * W r u₂) := by ring
          omega
        exact_mod_cast h4
      exact Nat.le_of_mul_le_mul_left hquad (by omega)
    rcases hheavy (Fintype.card V) (Finset.card_le_univ _) hru₁ with ⟨x₁, q₁, hq₁, hnr₁, hb₁⟩
    rcases hheavy (Fintype.card V) (Finset.card_le_univ _) hru₂ with ⟨x₂, q₂, hq₂, hnr₂, hb₂⟩
    let p₁ : T.Walk r x₁ := .cons hru₁ q₁; let p₂ : T.Walk r x₂ := .cons hru₂ q₂
    let P : T.Walk x₁ x₂ := p₁.reverse.append p₂
    have hq₁B : ∀ w ∈ q₁.support, w ∈ B r u₁ := fun w hw =>
      hmemB.2 ⟨q₁.takeUntil w hw, hq₁.takeUntil hw,
        fun hr' => hnr₁ (q₁.support_takeUntil_subset_support hw hr')⟩
    have hq₂B : ∀ w ∈ q₂.support, w ∈ B r u₂ := fun w hw =>
      hmemB.2 ⟨q₂.takeUntil w hw, hq₂.takeUntil hw,
        fun hr' => hnr₂ (q₂.support_takeUntil_subset_support hw hr')⟩
    have hdisj12 : Disjoint q₁.support.toFinset q₂.support.toFinset :=
      disjoint_left.2 fun w hw₁ hw₂ => disjoint_left.1
        (hdisj_nbr hru₁ hru₂ hu₂₁.symm) (hq₁B w (List.mem_toFinset.1 hw₁))
        (hq₂B w (List.mem_toFinset.1 hw₂))
    have hP : P.IsPath := by
      rw [Walk.isPath_def, Walk.support_append]
      have hp₁p : p₁.reverse.IsPath :=
        Walk.IsPath.reverse ((Walk.cons_isPath_iff hru₁ q₁).2 ⟨hq₁, hnr₁⟩)
      have htail2 : p₂.support.tail = q₂.support := rfl; rw [htail2]
      refine List.nodup_append.2 ⟨hp₁p.support_nodup, hq₂.support_nodup, fun a ha b hb heq => ?_⟩
      subst heq; rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hnr₂ hb
      · exact disjoint_left.1 hdisj12 (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb)
    have hPsup : P.support.toFinset = insert r (q₁.support.toFinset ∪ q₂.support.toFinset) := by
      ext w
      simp [P, p₁, p₂, Walk.support_append, Walk.support_reverse]
    have hpos_deg : ∀ w ∈ P.support.toFinset, 1 ≤ T.degree w := fun w _ => by
      by_cases hwr : w = r
      · subst hwr; change 1 ≤ d; omega
      · rcases hT.connected w r with ⟨qw⟩; cases qw with
        | nil => exact (hwr rfl).elim
        | @cons _ z _ hwz _ =>
          rw [← card_neighborFinset_eq_degree]
          exact card_pos.2 ⟨z, (mem_neighborFinset ..).2 hwz⟩
    have hincP : d + (∑ w ∈ q₁.support.toFinset, (T.degree w - 1)) +
        (∑ w ∈ q₂.support.toFinset, (T.degree w - 1)) ≤ maxPathIncidentEdges T := by
      have heq_inc := h_11 T hT P hP; have hcardP : P.support.toFinset.card = P.length + 1 := by
        rw [List.toFinset_card_of_nodup hP.support_nodup, P.length_support]
      have hsum1 : (∑ w ∈ P.support.toFinset, (T.degree w - 1)) + P.support.toFinset.card =
          ∑ w ∈ P.support.toFinset, T.degree w := by
        conv_lhs => rw [card_eq_sum_ones, ← sum_add_distrib]
        exact sum_congr rfl fun w hw => Nat.sub_add_cancel (hpos_deg w hw)
      have hsplit : ∑ w ∈ P.support.toFinset, (T.degree w - 1) = (d - 1) +
          ((∑ w ∈ q₁.support.toFinset, (T.degree w - 1)) +
            (∑ w ∈ q₂.support.toFinset, (T.degree w - 1))) := by
        rw [hPsup, sum_insert (by simp [hnr₁, hnr₂]), Finset.sum_union hdisj12]
      have hM : (T.edgeFinset.filter fun e => ∃ w ∈ P.support, w ∈ e).card ≤
          maxPathIncidentEdges T :=
        le_csSup ⟨T.edgeFinset.card, fun _ ⟨_, _, _, _, hm⟩ => hm ▸ Finset.card_filter_le _ _⟩
          ⟨x₁, x₂, P, hP, rfl⟩
      omega
    calc L ^ 6 = (L ^ 2) ^ 3 := by ring
      _ ≤ (d ^ 2 * W r u₁ * W r u₂) ^ 3 := Nat.pow_le_pow_left hLsq 3
      _ = d ^ 6 * W r u₁ ^ 3 * W r u₂ ^ 3 := by ring
      _ ≤ 3 ^ (d + 4) * 3 ^ (∑ w ∈ q₁.support.toFinset, (T.degree w - 1)) *
            3 ^ (∑ w ∈ q₂.support.toFinset, (T.degree w - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (h_55 d hd2) hb₁) hb₂
      _ = 3 ^ (d + 4 + (∑ w ∈ q₁.support.toFinset, (T.degree w - 1)) +
            (∑ w ∈ q₂.support.toFinset, (T.degree w - 1))) := by rw [← pow_add, ← pow_add]
      _ ≤ 3 ^ (maxPathIncidentEdges T + 4) := Nat.pow_le_pow_right (by omega) (by omega)

open Finset in
open SimpleGraph in
/-- **Sharpness of the extremal tree barrier on balanced ternary trees `T_{3, h}`**: for every
`h >= 1`, `T_{3, h} = balancedTernaryTree h` is a tree with `leafCount T_{3, h} = 3 ^ h` and
`maxPathIncidentEdges T_{3, h} = 6 * h - 3` (attaining `|F(T_{3, h})|^6 = 3^(M(T_{3, h}) + 3)`),
and its generalized Hertz graph `T_{3, h}~` is connected, simple, and bipartite of maximum degree
`3 ^ h` with `(3 ^ h - 2) / (6 * h - 2) <= def_wloc(T_{3, h}~)` and
`3 ^ h <= def(T_{3, h}~) + 6 * h - 1`. -/
theorem balancedTernaryTree_sharp_barrier (h : ℕ) (hh : 1 ≤ h)
    [DecidableRel (balancedTernaryTree h).Adj]
    [DecidableRel (generalizedHertzGraph (balancedTernaryTree h)).Adj] :
    let T := balancedTernaryTree h; let G := generalizedHertzGraph T
    T.IsTree ∧
    leafCount T = 3 ^ h ∧
    maxPathIncidentEdges T = 6 * h - 3 ∧
    leafCount T ^ 6 = 3 ^ (maxPathIncidentEdges T + 3) ∧
    G.Connected ∧ G.IsBipartite ∧ G.maxDegree = 3 ^ h ∧
    (3 ^ h - 2) / (6 * h - 2) ≤ weakLocalDef G ∧
    3 ^ h ≤ deficiency G + 6 * h - 1 := by
  classical
  intro T G
  let V := Σ d : Fin (h + 1), Fin d.1 → Fin 3
  let parent : ∀ x : V, 0 < x.1.1 → V := fun x hx =>
    ⟨⟨x.1.1 - 1, by omega⟩, fun i => x.2 ⟨i.1, by have := i.2; dsimp at this; omega⟩⟩
  let child : ∀ x : V, x.1.1 < h → Fin 3 → V := fun x hx a =>
    ⟨⟨x.1.1 + 1, by omega⟩, fun i => if hi : i.1 < x.1.1 then x.2 ⟨i.1, hi⟩ else a⟩
  have hadj_parent : ∀ (x : V) (hx : 0 < x.1.1), T.Adj (parent x hx) x := fun x hx =>
    Or.inl ⟨by dsimp [parent]; omega, fun _ => rfl⟩
  have hadj_child : ∀ (x : V) (hx : x.1.1 < h) (a : Fin 3), T.Adj x (child x hx a) :=
    fun x hx a => Or.inl ⟨rfl, fun i => by dsimp [child]; rw [if_pos i.2]⟩
  have hchild_inj : ∀ (x : V) (hx : x.1.1 < h), Function.Injective (child x hx) :=
    fun x hx a b hab => by
      have h2 := eq_of_heq (Sigma.mk.inj hab).2; have h3 := congrFun h2 ⟨x.1.1, Nat.lt_succ_self _⟩
      simpa [child] using h3
  have hparent_unique : ∀ {u x : V}, T.Adj u x → u.1.1 + 1 = x.1.1 →
      ∀ (hx : 0 < x.1.1), u = parent x hx := fun {u x} hux hd hx => by
    rcases u with ⟨⟨du, hdu⟩, fu⟩; rcases x with ⟨⟨dx, hdx⟩, fx⟩; dsimp at hd hx
    have hde : du = dx - 1 := by omega
    subst hde; rcases hux with ⟨_, hf⟩ | ⟨hd', _⟩
    · refine Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun i => hf i))
    · dsimp at hd'; omega
  have hconnT : T.Connected := by
    let root : V := ⟨⟨0, by omega⟩, Fin.elim0⟩
    have toRoot : ∀ (k : ℕ) (x : V), x.1.1 = k → T.Reachable root x := by
      intro k
      induction k with
      | zero =>
        intro x hx; have he : x = root := by
          rcases x with ⟨⟨d, hd⟩, f⟩; dsimp at hx; subst hx
          exact Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun i => Fin.elim0 i))
        exact he ▸ (Reachable.refl root : T.Reachable root root)
      | succ k ih =>
        intro x hx; have hpos : 0 < x.1.1 := by omega
        exact (ih (parent x hpos) (by dsimp [parent]; omega)).trans (hadj_parent x hpos).reachable
    exact Connected.mk fun x y => (toRoot x.1.1 x rfl).symm.trans (toRoot y.1.1 y rfl)
  have hacycT : T.IsAcyclic := by
    intro v p hp; have hne : p.support ≠ [] := Walk.support_ne_nil p
    let S := p.support.toFinset
    have hSne : S.Nonempty := ⟨v, List.mem_toFinset.2 p.start_mem_support⟩
    rcases Finset.exists_max_image S (fun x : V => x.1.1) hSne with ⟨x, hxS, hxmax⟩
    have hx_mem : x ∈ p.support := List.mem_toFinset.1 hxS; let q := p.rotate x hx_mem
    have hq : q.IsCycle := hp.rotate hx_mem; have hlen3 : 3 ≤ q.length := hq.three_le_length
    have hrot_sub : ∀ z ∈ q.support, z ∈ S := fun z hz => List.mem_toFinset.2 (by
      have h1 := ((p.dropUntil x hx_mem).mem_support_append_iff (p.takeUntil x hx_mem)).1 hz
      rw [← p.take_spec hx_mem]
      exact ((p.takeUntil x hx_mem).mem_support_append_iff (p.dropUntil x hx_mem)).2 h1.symm)
    cases hqe : q with
    | nil => simp [hqe] at hlen3
    | @cons _ u₁ _ h1 r =>
      have hu₁S : u₁ ∈ S := hrot_sub u₁ (by simp [hqe, Walk.support_cons])
      let u₂ := r.getVert (r.length - 1); have hu₂x : T.Adj u₂ x := by
        have hrl : 1 ≤ r.length := by simp [hqe] at hlen3; omega
        simpa [u₂, Nat.sub_add_cancel hrl] using
          r.adj_getVert_succ (by omega : r.length - 1 < r.length)
      have hu₂S : u₂ ∈ S := hrot_sub u₂ (by
        rw [hqe, Walk.support_cons]
        exact List.mem_cons_of_mem _ (r.getVert_mem_support _))
      have hd1 : u₁.1.1 + 1 = x.1.1 := by
        have hle := hxmax u₁ hu₁S; rcases h1 with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
      have hd2 : u₂.1.1 + 1 = x.1.1 := by
        have hle := hxmax u₂ hu₂S; rcases hu₂x with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
      have hpos : 0 < x.1.1 := by omega
      have hu12 : u₁ = u₂ :=
        (hparent_unique h1.symm hd1 hpos).trans (hparent_unique hu₂x hd2 hpos).symm
      have hnd_tail : r.support.Nodup := by
        simpa [hqe, Walk.support_cons] using hq.support_nodup
      have h0 : r.getVert 0 = u₁ := Walk.getVert_zero r
      have hgv_inj : (0 : ℕ) = r.length - 1 := by
        have hlen_r : 2 ≤ r.length := by simp [hqe] at hlen3; omega
        have hgv : ∀ {a b : V} (w : T.Walk a b) (j : ℕ) (hj : j < w.support.length),
            w.getVert j = w.support[j]'hj := by
          intro a b w
          induction w with
          | nil => intro j hj; cases j with | zero => rfl | succ _ => simp at hj
          | @cons _ _ _ _ s ihs =>
            intro j hj; cases j with | zero => rfl | succ j' => exact ihs j' (by simpa using hj)
        have hls : r.support.length = r.length + 1 := r.length_support
        have heq : r.support[0]'(by omega) = r.support[r.length - 1]'(by omega) :=
          (hgv r 0 (by omega)).symm.trans ((h0.trans hu12).trans (hgv r (r.length - 1) (by omega)))
        exact (List.Nodup.getElem_inj_iff hnd_tail).1 heq
      have hql : q.length = r.length + 1 := by rw [hqe]; rfl
      omega
  have htree : T.IsTree := ⟨hconnT, hacycT⟩
  have hdegT : ∀ x : V, T.degree x =
      (if 0 < x.1.1 then 1 else 0) + (if x.1.1 < h then 3 else 0) := fun x => by
    rw [← card_neighborFinset_eq_degree]
    let Pset : Finset V := if hx : 0 < x.1.1 then {parent x hx} else ∅
    let Cset : Finset V := if hx : x.1.1 < h then univ.image (child x hx) else ∅
    have heq : T.neighborFinset x = Pset ∪ Cset := by
      ext y; rw [mem_neighborFinset]; simp only [mem_union]; constructor
      · intro hxy; rcases hxy with ⟨hd, hf⟩ | ⟨hd, hf⟩
        · right; have hlt : x.1.1 < h := by have := y.1.2; omega
          simp only [Cset, dif_pos hlt, mem_image, mem_univ, true_and]
          refine ⟨y.2 ⟨x.1.1, by omega⟩, ?_⟩
          rcases y with ⟨⟨dy, hdy⟩, fy⟩; dsimp at hd hf ⊢; subst hd
          refine Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun i => ?_))
          by_cases hi : i.1 < x.1.1
          · dsimp only [child]; rw [dif_pos hi]; exact hf ⟨i.1, hi⟩
          · dsimp only [child]; rw [dif_neg hi]; have _ : i.1 < x.1.1 + 1 := i.2
            congr 1; exact Fin.ext (by dsimp; omega)
        · left; have hpos : 0 < x.1.1 := by omega
          simp only [Pset, dif_pos hpos, mem_singleton]
          exact hparent_unique (Or.inl ⟨hd, hf⟩) hd hpos
      · rintro (hy | hy)
        · by_cases hpos : 0 < x.1.1
          · simp only [Pset, dif_pos hpos, mem_singleton] at hy
            exact hy ▸ (hadj_parent x hpos).symm
          · simp [Pset, hpos] at hy
        · by_cases hlt : x.1.1 < h
          · simp only [Cset, dif_pos hlt, mem_image, mem_univ, true_and] at hy
            rcases hy with ⟨a, rfl⟩; exact hadj_child x hlt a
          · simp [Cset, hlt] at hy
    have hdisj : Disjoint Pset Cset := disjoint_left.2 fun y hyP hyC => by
      by_cases hpos : 0 < x.1.1
      · by_cases hlt : x.1.1 < h
        · simp only [Pset, dif_pos hpos, mem_singleton] at hyP
          simp only [Cset, dif_pos hlt, mem_image, mem_univ, true_and] at hyC
          rcases hyC with ⟨a, ha⟩; have := congrArg (fun z : V => z.1.1) (ha.trans hyP)
          dsimp [child, parent] at this; omega
        · simp [Cset, hlt] at hyC
      · simp [Pset, hpos] at hyP
    have hPc : Pset.card = if 0 < x.1.1 then 1 else 0 := by
      by_cases hpos : 0 < x.1.1 <;> simp [Pset, hpos]
    have hCc : Cset.card = if x.1.1 < h then 3 else 0 := by
      by_cases hlt : x.1.1 < h
      · simp [Cset, hlt, card_image_of_injective _ (hchild_inj x hlt)]
      · simp [Cset, hlt]
    rw [heq, card_union_of_disjoint hdisj, hPc, hCc]
  have hleaves : leafCount T = 3 ^ h := by
    dsimp [leafCount]; have hiff : ∀ x : V, T.degree x = 1 ↔ x.1.1 = h := fun x => by
      rw [hdegT x]; have := x.1.2; split_ifs <;> omega
    let dh : Fin (h + 1) := ⟨h, Nat.lt_succ_self h⟩
    have heq : (univ.filter fun x : V => T.degree x = 1) =
        univ.image (fun f : Fin h → Fin 3 => (⟨dh, f⟩ : V)) := by
      ext x; simp only [mem_filter, mem_univ, true_and, hiff, mem_image]; constructor
      · intro hx; rcases x with ⟨⟨d, hd⟩, f⟩; dsimp at hx; subst hx; exact ⟨f, rfl⟩
      · rintro ⟨f, rfl⟩; rfl
    have hinj : Function.Injective (fun f : Fin h → Fin 3 => (⟨dh, f⟩ : V)) :=
      fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
    rw [heq, card_image_of_injective _ hinj]
    simp
  have hMT : maxPathIncidentEdges T = 6 * h - 3 := by
    have hdesc_path : ∀ {a b : V} (q : T.Walk a b), q.IsPath →
        (∀ w ∈ q.support, w ≠ a → a.1.1 < w.1.1) →
        q.length ≤ h - a.1.1 ∧
        (∑ w ∈ q.support.toFinset.erase a, (T.degree w - 1)) ≤ 3 * (h - a.1.1 - 1) := by
      intro a b q hq hgt; have hstrict : ∀ (j : ℕ) (hj : j < q.length),
          (q.getVert j).1.1 + 1 = (q.getVert (j + 1)).1.1 := by
        intro j
        induction j with
        | zero =>
          intro hj; have hadj := q.adj_getVert_succ hj; have hne : q.getVert 1 ≠ a := by
            cases q with
            | nil => simp at hj
            | @cons _ c _ hac r' =>
              simpa [Walk.getVert_cons_succ] using (T.ne_of_adj hac).symm
          have hlt : a.1.1 < (q.getVert 1).1.1 := hgt _ (q.getVert_mem_support 1) hne
          have hg0 : (q.getVert 0).1.1 = a.1.1 := congrArg (fun z : V => z.1.1) q.getVert_zero
          change T.Adj (q.getVert 0) (q.getVert 1) at hadj
          rcases hadj with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
        | succ j ihj =>
          intro hj; have hprev := ihj (by omega)
          have hadj1 := q.adj_getVert_succ (by omega : j < q.length)
          have hadj2 := q.adj_getVert_succ hj
          have hadj2' := hadj2; rcases hadj2 with ⟨hd, _⟩ | ⟨hd, _⟩
          · exact hd
          · have hpos : 0 < (q.getVert (j + 1)).1.1 := by omega
            have heq : q.getVert j = q.getVert (j + 2) := (hparent_unique hadj1 hprev hpos).trans
                (hparent_unique hadj2'.symm hd hpos).symm
            have hgv : ∀ {x y : V} (w : T.Walk x y) (t : ℕ) (ht : t < w.support.length),
                w.getVert t = w.support[t]'ht := by
              intro x y w
              induction w with
              | nil => intro t ht; simp only [Walk.support_nil,
                  List.length_singleton, Nat.lt_one_iff] at ht; subst ht; rfl
              | @cons _ _ _ _ s ihs =>
                intro t ht; cases t with | zero => rfl | succ t' => exact ihs t' (by simpa using ht)
            have hls := q.length_support; rw [hgv q j (by omega), hgv q (j + 2) (by omega)] at heq
            exact absurd ((List.Nodup.getElem_inj_iff hq.support_nodup).1 heq) (by omega)
      have hdepth : ∀ (j : ℕ) (hj : j ≤ q.length), (q.getVert j).1.1 = a.1.1 + j := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj; have := ihj (by omega); have := hstrict j (by omega); omega
      have hlen_le : q.length ≤ h - a.1.1 := by
        have := hdepth q.length le_rfl; have := (q.getVert q.length).1.2; omega
      refine ⟨hlen_le, ?_⟩
      let inner := (q.support.toFinset.erase a).filter fun w : V => w.1.1 < h
      have hsum_eq : ∑ w ∈ q.support.toFinset.erase a, (T.degree w - 1) =
          ∑ w ∈ inner, (T.degree w - 1) := by
        symm; refine Finset.sum_subset (filter_subset _ _) fun w hw hni => ?_
        have hnh : ¬ w.1.1 < h := fun hlt => hni (mem_filter.2 ⟨hw, hlt⟩)
        have hpos : 0 < w.1.1 := by have := w.1.2; omega
        rw [hdegT w, if_pos hpos, if_neg hnh]; simp
      have hinner_le : inner.card ≤ h - a.1.1 - 1 := by
        have hinj : ∀ w ∈ inner, ∃ m : Fin (h - a.1.1 - 1), w.1.1 = a.1.1 + 1 + m.1 := by
          intro w hw; rcases mem_filter.1 hw with ⟨hwa, hwh⟩; rcases mem_erase.1 hwa with ⟨hne, hws⟩
          have hgt' : a.1.1 < w.1.1 := hgt w (List.mem_toFinset.1 hws) hne
          have hwh' : w.1.1 < h := by have _ := w.1.2; omega
          exact ⟨⟨w.1.1 - a.1.1 - 1, by omega⟩, by dsimp; omega⟩
        have hsub : inner.image (fun w : V => w.1.1) ⊆ Finset.Ico (a.1.1 + 1) h := by
          intro d hd; rcases mem_image.1 hd with ⟨w, hw, rfl⟩
          rcases hinj w hw with ⟨m, hm⟩; exact mem_Ico.2 ⟨by omega, by omega⟩
        have hinjOn : Set.InjOn (fun w : V => w.1.1) inner := by
          intro w₁ hw₁ w₂ hw₂ hde; have hm₁ : w₁ ∈ q.support :=
            List.mem_toFinset.1 (mem_erase.1 (mem_filter.1 hw₁).1).2
          have hm₂ : w₂ ∈ q.support := List.mem_toFinset.1 (mem_erase.1 (mem_filter.1 hw₂).1).2
          rcases List.getElem_of_mem hm₁ with ⟨j₁, hj₁, rfl⟩
          rcases List.getElem_of_mem hm₂ with ⟨j₂, hj₂, rfl⟩
          have hgv : ∀ {x y : V} (w : T.Walk x y) (t : ℕ) (ht : t < w.support.length),
              w.getVert t = w.support[t]'ht := by
            intro x y w
            induction w with
            | nil => intro t ht; cases t with | zero => rfl | succ _ => simp at ht
            | @cons _ _ _ _ s ihs =>
              intro t ht; cases t with | zero => rfl | succ t' => exact ihs t' (by simpa using ht)
          have hls := q.length_support; have hd1 := hdepth j₁ (by omega); rw [hgv q j₁ hj₁] at hd1
          have hd2 := hdepth j₂ (by omega); rw [hgv q j₂ hj₂] at hd2
          have hje : j₁ = j₂ := by linarith
          subst hje; rfl
        have hc := card_le_card hsub
        rw [Finset.card_image_of_injOn hinjOn, Nat.card_Ico] at hc; omega
      rw [hsum_eq]
      calc ∑ w ∈ inner, (T.degree w - 1) ≤ ∑ _ ∈ inner, 3 := sum_le_sum fun w hw => by
            rw [hdegT w]; split_ifs <;> omega
        _ = 3 * inner.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 * (h - a.1.1 - 1) := Nat.mul_le_mul_left 3 hinner_le
    have hub : ∀ (u v : V) (p : T.Walk u v), p.IsPath →
        (T.edgeFinset.filter fun e => ∃ w ∈ p.support, w ∈ e).card ≤ 6 * h - 3 := by
      intro u v p hp; rcases Finset.exists_min_image p.support.toFinset (fun w : V => w.1.1)
        ⟨u, List.mem_toFinset.2 p.start_mem_support⟩ with ⟨a, haS, hamin⟩
      have ham : a ∈ p.support := List.mem_toFinset.1 haS
      let q₁ : T.Walk a u := (p.takeUntil a ham).reverse; let q₂ : T.Walk a v := p.dropUntil a ham
      have hq₁ : q₁.IsPath := Walk.IsPath.reverse (hp.takeUntil ham)
      have hq₂ : q₂.IsPath := hp.dropUntil ham
      have hmin_strict : ∀ {b : V} (q : T.Walk a b), q.IsPath →
          (∀ w ∈ q.support, a.1.1 ≤ w.1.1) → ∀ w ∈ q.support, w ≠ a → a.1.1 < w.1.1 := by
        intro b q hqp hge w hw hwa; refine lt_of_le_of_ne (hge w hw) fun heq => hwa ?_
        rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
        have hgv : ∀ {x y : V} (s : T.Walk x y) (t : ℕ) (ht : t < s.support.length),
            s.getVert t = s.support[t]'ht := by
          intro x y s
          induction s with
          | nil => intro t ht; cases t with | zero => rfl | succ _ => simp at ht
          | @cons _ _ _ _ s' ihs =>
            intro t ht; cases t with | zero => rfl | succ t' => exact ihs t' (by simpa using ht)
        have hls := q.length_support; have hstep : ∀ (t : ℕ) (ht : t ≤ q.length),
            (t = 0 ∧ q.getVert t = a) ∨ (1 ≤ t ∧ a.1.1 < (q.getVert t).1.1 ∧
              (q.getVert (t - 1)).1.1 + 1 = (q.getVert t).1.1) := by
          intro t; induction t with
          | zero => intro _; exact Or.inl ⟨rfl, q.getVert_zero⟩
          | succ t iht =>
            intro ht; have hadj := q.adj_getVert_succ (by omega : t < q.length)
            rcases iht (by omega) with ⟨rfl, h0⟩ | ⟨ht1, hlt_t, hprev⟩
            · have hge1 := hge _ (q.getVert_mem_support 1)
              have h0d : (q.getVert 0).1.1 = a.1.1 := congrArg (fun z : V => z.1.1) h0
              change T.Adj (q.getVert 0) (q.getVert 1) at hadj
              have hd1 : a.1.1 + 1 = (q.getVert 1).1.1 := by
                rcases hadj with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
              exact Or.inr ⟨by omega, show a.1.1 < (q.getVert 1).1.1 by omega,
                show (q.getVert 0).1.1 + 1 = (q.getVert 1).1.1 by omega⟩
            · have hadj' := hadj; rcases hadj with ⟨hd, _⟩ | ⟨hd, _⟩
              · exact Or.inr ⟨by omega, by omega, hd⟩
              · have hpos : 0 < (q.getVert t).1.1 := by omega
                have hadj0 : T.Adj (q.getVert (t - 1)) (q.getVert t) := by
                  simpa [Nat.sub_add_cancel ht1] using
                    q.adj_getVert_succ (by omega : t - 1 < q.length)
                have heqv := (hparent_unique hadj0 hprev hpos).trans
                  (hparent_unique hadj'.symm hd hpos).symm
                have hinj := (List.Nodup.getElem_inj_iff hqp.support_nodup).1
                  ((hgv q (t - 1) (by omega)).symm.trans (heqv.trans (hgv q (t + 1) (by omega))))
                omega
        rcases hstep j (by omega) with ⟨rfl, h0⟩ | ⟨_, hgtj, _⟩
        · rw [← hgv q 0 hj]; exact h0
        · rw [hgv q j hj] at hgtj; omega
      have hb₁ := (hdesc_path q₁ hq₁ (hmin_strict q₁ hq₁ fun w hw => hamin w
        (List.mem_toFinset.2 (p.support_takeUntil_subset_support ham
          (by simpa [q₁] using hw))))).2
      have hb₂ := (hdesc_path q₂ hq₂ (hmin_strict q₂ hq₂ fun w hw => hamin w
        (List.mem_toFinset.2 (p.support_dropUntil_subset_support ham hw)))).2
      have hsup : p.support.toFinset = insert a
          ((q₁.support.toFinset.erase a) ∪ (q₂.support.toFinset.erase a)) := by
        have hsp : p = (p.takeUntil a ham).append (p.dropUntil a ham) := (p.take_spec ham).symm
        ext w; have : w ∈ p.support ↔ w ∈ (p.takeUntil a ham).support ∨ w ∈ q₂.support := by
          conv_lhs => rw [hsp]
          rw [Walk.mem_support_append_iff]
        simp only [List.mem_toFinset, this, mem_insert, mem_union, mem_erase,
          q₁, Walk.support_reverse, List.mem_reverse]
        by_cases hwa : w = a
        · cases hwa; simp
        · simp [hwa]
      have hsum_le : ∑ w ∈ p.support.toFinset, (T.degree w - 1) ≤ 6 * h - 4 := by
        rw [hsup, sum_insert (by simp)]
        have hu_le : ∑ w ∈ (q₁.support.toFinset.erase a) ∪ (q₂.support.toFinset.erase a),
            (T.degree w - 1) ≤ 6 * (h - a.1.1 - 1) := by
          refine le_trans ?_ ((Nat.add_le_add hb₁ hb₂).trans (by omega))
          rw [← Finset.sum_union_inter]; exact Nat.le_add_right _ _
        have _ : 6 * (h - a.1.1 - 1) = 3 * (h - a.1.1 - 1) + 3 * (h - a.1.1 - 1) := by ring
        rw [hdegT a]; have := a.1.2; split_ifs <;> omega
      have hinc := h_11 T htree p hp
      have hpos : ∀ w ∈ p.support.toFinset, 1 ≤ T.degree w := fun w _ => by
        rw [hdegT w]; split_ifs <;> omega
      have hadd : (∑ w ∈ p.support.toFinset, (T.degree w - 1)) + p.support.toFinset.card =
          ∑ w ∈ p.support.toFinset, T.degree w := by
        have h1 : p.support.toFinset.card = ∑ _ ∈ p.support.toFinset, 1 := by simp
        rw [h1, ← sum_add_distrib]; exact sum_congr rfl fun w hw => Nat.sub_add_cancel (hpos w hw)
      have hcp : p.support.toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
      omega
    have hlb : 6 * h - 3 ≤ maxPathIncidentEdges T := by
      let mkV : Fin 3 → ∀ k : ℕ, k ≤ h → V := fun c k hk => ⟨⟨k, by omega⟩, fun _ => c⟩
      have hwalk : ∀ (c : Fin 3) (k : ℕ) (hk : k ≤ h),
          ∃ q : T.Walk (mkV c 0 (by omega)) (mkV c k hk), q.IsPath ∧
            q.support.toFinset = (Finset.range (k + 1)).image
              (fun j => mkV c (min j k) (by omega)) := by
        intro c k
        induction k with
        | zero =>
          intro hk; exact ⟨.nil, .nil, by simp⟩
        | succ k ih =>
          intro hk; rcases ih (by omega) with ⟨q, hq, hqs⟩
          have hadj : T.Adj (mkV c k (by omega)) (mkV c (k + 1) hk) := Or.inl ⟨rfl, fun _ => rfl⟩
          let q' := q.append (.cons hadj .nil)
          have hnmem : mkV c (k + 1) hk ∉ q.support := fun hm => by
            have : mkV c (k + 1) hk ∈ q.support.toFinset := List.mem_toFinset.2 hm; rw [hqs] at this
            rcases mem_image.1 this with ⟨j, _, he⟩
            have := congrArg (fun z : V => z.1.1) he; dsimp [mkV] at this; omega
          have hq' : q'.IsPath := by
            rw [Walk.isPath_def, Walk.support_append]
            exact List.nodup_append.2 ⟨hq.support_nodup, List.nodup_singleton _,
              fun a ha b hb he => by
                simp only [Walk.support_cons, Walk.support_nil,
                  List.tail_cons, List.mem_singleton] at hb
                subst hb he; exact hnmem ha⟩
          refine ⟨q', hq', ?_⟩
          ext w
          simp only [q', List.mem_toFinset, Walk.mem_support_append_iff,
            Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false]
          have hmem_q : w ∈ q.support ↔ w ∈ q.support.toFinset := List.mem_toFinset.symm
          rw [hmem_q, hqs]; simp only [mem_image, mem_range]
          have hmke : ∀ {d₁ d₂ : ℕ} (h₁ : d₁ ≤ h) (h₂ : d₂ ≤ h), d₁ = d₂ →
              mkV c d₁ h₁ = mkV c d₂ h₂ := by rintro _ _ _ _ rfl; rfl
          constructor
          · rintro (⟨j, hj, rfl⟩ | hwk | hwk1)
            · exact ⟨j, by omega, hmke (by omega) (by omega) (by omega)⟩
            · exact ⟨k, by omega, (hmke (by omega) (by omega) (by omega)).trans hwk.symm⟩
            · exact ⟨k + 1, by omega, (hmke (by omega) (by omega) (by omega)).trans hwk1.symm⟩
          · rintro ⟨j, hj, rfl⟩
            by_cases hjk : j ≤ k
            · exact Or.inl ⟨j, by omega, hmke (by omega) (by omega) (by omega)⟩
            · exact Or.inr (Or.inr (hmke (by omega) (by omega) (by omega)))
      rcases hwalk 0 h le_rfl with ⟨q₀, hq₀, hqs₀⟩; rcases hwalk 1 h le_rfl with ⟨q₁, hq₁, hqs₁⟩
      have hsame_root : mkV 0 0 (by omega) = mkV 1 0 (by omega) :=
        Sigma.ext (Fin.ext rfl) (heq_of_eq (funext fun i => Fin.elim0 i))
      have hcsup : ∀ {u₁ u₂ v : V} (he : u₁ = u₂) (w : T.Walk u₂ v),
          (he ▸ w).support = w.support := by rintro _ _ _ rfl _; rfl
      have hcpath : ∀ {u₁ u₂ v : V} (he : u₁ = u₂) (w : T.Walk u₂ v),
          w.IsPath → (he ▸ w).IsPath := by rintro _ _ _ rfl _ hp; exact hp
      let q₁' : T.Walk (mkV 0 0 (by omega)) (mkV 1 h le_rfl) := hsame_root ▸ q₁
      have hq₁'sup : q₁'.support = q₁.support := hcsup hsame_root q₁
      have hdisj01 : ∀ w, w ∈ q₀.support → w ∈ q₁'.support → w = mkV 0 0 (by omega) := by
        intro w hw₀ hw₁; have h0 : w ∈ q₀.support.toFinset := List.mem_toFinset.2 hw₀
        have h1 : w ∈ q₁.support.toFinset := List.mem_toFinset.2 (hq₁'sup ▸ hw₁)
        rw [hqs₀] at h0; rw [hqs₁] at h1; rcases mem_image.1 h0 with ⟨j₀, hj₀, rfl⟩
        rcases mem_image.1 h1 with ⟨j₁, hj₁, he⟩; by_cases hj : min j₁ h = 0
        · simp [hj] at he; exact he.symm.trans hsame_root.symm
        · have hpos : 0 < min j₁ h := by omega
          have hcfn : ∀ {z₁ z₂ : V} (e : z₁ = z₂) (hp : 0 < z₁.1.1),
              ∃ hp' : 0 < z₂.1.1, z₁.2 ⟨0, hp⟩ = z₂.2 ⟨0, hp'⟩ := by
            rintro _ _ rfl hp; exact ⟨hp, rfl⟩
          rcases hcfn he hpos with ⟨_, hf⟩
          simp [mkV] at hf
      let P : T.Walk (mkV 0 h le_rfl) (mkV 1 h le_rfl) := q₀.reverse.append q₁'
      have hq₁'p : q₁'.IsPath := hcpath hsame_root q₁ hq₁; have hP : P.IsPath := by
        rw [Walk.isPath_def, Walk.support_append]
        refine List.nodup_append.2 ⟨(Walk.IsPath.reverse hq₀).support_nodup,
          hq₁'p.support_nodup.tail, fun a ha b hb he => ?_⟩
        subst he; rw [Walk.support_reverse, List.mem_reverse] at ha
        have har : a = mkV 0 0 (by omega) := hdisj01 a ha (List.mem_of_mem_tail hb); subst har
        have hnd := hq₁'p.support_nodup; cases hsp : q₁'.support with
        | nil => exact absurd hsp (Walk.support_ne_nil _)
        | cons x tl =>
          have hxr : x = mkV 0 0 (by omega) := by
            have hs := q₁'.cons_tail_support; rw [hsp] at hs; exact (List.cons.inj hs).1.symm
          rw [hsp] at hnd hb; exact (List.nodup_cons.1 hnd).1 (hxr.symm ▸ hb)
      have hsum_arm : ∀ (c : Fin 3),
          ∑ w ∈ ((Finset.range (h + 1)).image fun j => mkV c (min j h) (by omega)).erase
            (mkV c 0 (by omega)), (T.degree w - 1) = 3 * (h - 1) := fun c => by
        have heq : ((Finset.range (h + 1)).image fun j => mkV c (min j h) (by omega)).erase
            (mkV c 0 (by omega)) =
              (Finset.Icc 1 h).image (fun j => mkV c (min j h) (by omega)) := by
          ext w; simp only [mem_erase, mem_image, mem_range, mem_Icc]; constructor
          · rintro ⟨hne, j, hj, rfl⟩
            refine ⟨j, ⟨?_, by omega⟩, rfl⟩
            by_contra hj0; have : j = 0 := by omega
            subst this; exact hne (by simp)
          · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
            refine ⟨fun he => ?_, j, by omega, rfl⟩
            have := congrArg (fun z : V => z.1.1) he; dsimp [mkV] at this; omega
        rw [heq, Finset.sum_image fun j₁ h₁ j₂ h₂ he => by
          have := congrArg (fun z : V => z.1.1) he; dsimp [mkV] at this
          have m₁ := mem_Icc.1 h₁; have m₂ := mem_Icc.1 h₂; omega]
        have hsplit : Finset.Icc 1 h = insert h (Finset.Ico 1 h) := by
          ext j; simp only [mem_Icc, mem_insert, mem_Ico]; omega
        rw [hsplit, sum_insert (by simp), show T.degree (mkV c (min h h) (by omega)) - 1 = 0 by
            rw [hdegT]; dsimp [mkV]; simp [show 0 < h by omega], zero_add]
        calc ∑ j ∈ Finset.Ico 1 h, (T.degree (mkV c (min j h) (by omega)) - 1)
            = ∑ _ ∈ Finset.Ico 1 h, 3 := sum_congr rfl fun j hj => by
                rcases mem_Ico.1 hj with ⟨h1, h2⟩
                have hmd : (mkV c (min j h) (by omega)).1.1 = j := by dsimp [mkV]; omega
                rw [hdegT, hmd, if_pos (by omega : 0 < j), if_pos h2]
          _ = 3 * (h - 1) := by rw [sum_const, smul_eq_mul, Nat.card_Ico, mul_comm]
      have hPsup : P.support.toFinset = insert (mkV 0 0 (by omega))
          ((q₀.support.toFinset.erase (mkV 0 0 (by omega))) ∪
           (q₁.support.toFinset.erase (mkV 1 0 (by omega)))) := by
        have hq₁'s : q₁'.support.toFinset = q₁.support.toFinset := congrArg List.toFinset hq₁'sup
        ext w
        simp only [P, List.mem_toFinset, Walk.mem_support_append_iff,
          Walk.support_reverse, List.mem_reverse, mem_insert,
          mem_union, mem_erase, ← hsame_root]
        have hm0 : w ∈ q₀.support ↔ w ∈ q₀.support.toFinset := List.mem_toFinset.symm
        have hm1 : w ∈ q₁'.support ↔ w ∈ q₁.support.toFinset := by
          rw [← hq₁'s]; exact List.mem_toFinset.symm
        rw [hm0, hm1]; by_cases hwr : w = mkV 0 0 (by omega)
        · subst hwr; simp [q₀.start_mem_support]
        · simp [hwr]
      have hdisj_e : Disjoint (q₀.support.toFinset.erase (mkV 0 0 (by omega)))
          (q₁.support.toFinset.erase (mkV 1 0 (by omega))) :=
        disjoint_left.2 fun w hw₀ hw₁ => (mem_erase.1 hw₀).1
          (hdisj01 w (List.mem_toFinset.1 (mem_erase.1 hw₀).2)
            (by rw [hq₁'sup]; exact List.mem_toFinset.1 (mem_erase.1 hw₁).2))
      have hsumP : ∑ w ∈ P.support.toFinset, (T.degree w - 1) = 6 * h - 4 := by
        rw [hPsup, sum_insert (by simp [← hsame_root]), Finset.sum_union hdisj_e,
          hqs₀, hqs₁, hsum_arm 0, hsum_arm 1, hdegT (mkV 0 0 (by omega))]
        have hmd : (mkV 0 0 (by omega)).1.1 = 0 := rfl
        rw [hmd, if_neg (by omega), if_pos (by omega : 0 < h)]; omega
      have hinc := h_11 T htree P hP
      have hadd : (∑ w ∈ P.support.toFinset, (T.degree w - 1)) + P.support.toFinset.card =
          ∑ w ∈ P.support.toFinset, T.degree w := by
        conv_lhs => rw [card_eq_sum_ones, ← sum_add_distrib]
        exact sum_congr rfl fun w _ =>
          Nat.sub_add_cancel (by rw [hdegT w]; split_ifs <;> omega)
      have hcp : P.support.toFinset.card = P.length + 1 := by
        rw [List.toFinset_card_of_nodup hP.support_nodup, P.length_support]
      have hcard_eq : (T.edgeFinset.filter fun e => ∃ w ∈ P.support, w ∈ e).card = 6 * h - 3 := by
        omega
      exact hcard_eq ▸ le_csSup
        ⟨T.edgeFinset.card, fun _ ⟨_, _, _, _, hm⟩ => hm ▸ Finset.card_filter_le _ _⟩
        ⟨_, _, P, hP, rfl⟩
    exact le_antisymm
      (csSup_le ⟨_, _, _, .nil (u := ⟨⟨0, by omega⟩, Fin.elim0⟩), .nil, rfl⟩
        fun _ ⟨u, v, p, hp, hm⟩ => hm ▸ hub u v p hp)
      hlb
  have hsharp : leafCount T ^ 6 = 3 ^ (maxPathIncidentEdges T + 3) := by
    rw [hleaves, hMT, ← pow_mul]; congr 1; omega
  have hleaf0 : T.degree (⟨⟨h, Nat.lt_succ_self h⟩, fun _ => 0⟩ : V) = 1 := by
    rw [hdegT]; simp [show 0 < h by omega]
  have hconnG : G.Connected := by
    let ℓ₀ : V := ⟨⟨h, Nat.lt_succ_self h⟩, fun _ => 0⟩
    have to0 : ∀ z : Option V, G.Reachable none z := by
      rintro (_ | v)
      · exact Reachable.refl none
      · rcases hconnT ℓ₀ v with ⟨p⟩
        have hp' : G.Walk (some ℓ₀) (some v) := p.map ⟨Option.some, fun h => h⟩
        exact (Adj.reachable hleaf0).trans ⟨hp'⟩
    exact Connected.mk fun x y => (to0 x).symm.trans (to0 y)
  have hbipG : G.IsBipartite := ⟨SimpleGraph.Coloring.mk
      (fun x => match x with
        | none => ⟨(h + 1) % 2, Nat.mod_lt _ (by omega)⟩
        | some v => ⟨v.1.1 % 2, Nat.mod_lt _ (by omega)⟩)
      (fun {x y} hxy => by
        cases x with
        | none =>
          cases y with
          | none => exact hxy.elim
          | some v =>
            change T.degree v = 1 at hxy; have hvh : v.1.1 = h := by
              rw [hdegT v] at hxy; have := v.1.2; split_ifs at hxy <;> omega
            intro he; have := Fin.mk.inj he; omega
        | some u =>
          cases y with
          | none =>
            change T.degree u = 1 at hxy; have huh : u.1.1 = h := by
              rw [hdegT u] at hxy; have := u.1.2; split_ifs at hxy <;> omega
            intro he; have := Fin.mk.inj he; omega
          | some v =>
            intro he; have := Fin.mk.inj he; rcases hxy with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega)⟩
  have hdeg0 : G.degree none = 3 ^ h := by
    rw [← card_neighborFinset_eq_degree, ← hleaves, leafCount]
    have : G.neighborFinset none = (univ.filter fun v : V => T.degree v = 1).image Option.some := by
      ext x; rw [G.mem_neighborFinset]; refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases x with _ | v; exacts [h.elim, mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ v, h⟩, rfl⟩]
      · rcases mem_image.1 h with ⟨v, hv, rfl⟩; exact (mem_filter.1 hv).2
    rw [this, card_image_of_injective _ (Option.some_injective _)]
  have hmaxG : G.maxDegree = 3 ^ h := le_antisymm
    (maxDegree_le_of_forall_degree_le G (3 ^ h) fun x => by
      cases x with
      | none => exact hdeg0.le
      | some v =>
        rw [← card_neighborFinset_eq_degree]; have hsub : G.neighborFinset (some v) ⊆
            if T.degree v = 1 then insert none ((T.neighborFinset v).image Option.some)
            else (T.neighborFinset v).image Option.some := by
          intro y hy; rw [G.mem_neighborFinset] at hy
          split_ifs with h1 <;> cases y
          · exact mem_insert_self ..
          · simp only [mem_insert, reduceCtorEq, mem_image, mem_neighborFinset,
              Option.some.injEq, exists_eq_right, false_or]; exact hy
          · exact False.elim (h1 hy)
          · simp only [mem_image, mem_neighborFinset, Option.some.injEq, exists_eq_right]; exact hy
        have h3h : 3 ≤ 3 ^ h := by
          refine le_of_eq_of_le (show _ = 3 ^ 1 from (pow_one 3).symm) ?_
          exact Nat.pow_le_pow_right (by omega) hh
        split_ifs at hsub with h1
        · have hc := (card_le_card hsub).trans (card_insert_le _ _)
          rw [card_image_of_injective _ (Option.some_injective _),
            T.card_neighborFinset_eq_degree, h1] at hc; omega
        · have hc := card_le_card hsub
          rw [card_image_of_injective _ (Option.some_injective _),
            T.card_neighborFinset_eq_degree, hdegT v] at hc
          by_cases hh1 : h = 1
          · subst hh1; have := v.1.2; split_ifs at hc <;> omega
          · have h9 : 9 ≤ 3 ^ h := by
              refine le_of_eq_of_le (show _ = 3 ^ 2 from by omega) ?_
              exact Nat.pow_le_pow_right (by omega) (by omega)
            split_ifs at hc <;> omega)
    (hdeg0 ▸ G.degree_le_maxDegree none)
  have hcardV : 2 ≤ Fintype.card V := by
    have : 3 ≤ leafCount T := by
      rw [hleaves]
      refine le_of_eq_of_le (show _ = 3 ^ 1 from (pow_one 3).symm) ?_
      exact Nat.pow_le_pow_right (by omega) hh
    have hle : leafCount T ≤ Fintype.card V := Finset.card_filter_le _ _; omega
  have hlbG := generalizedHertz_weakLocalDef_lower_bound T htree hcardV
  rw [hleaves, hMT, show 6 * h - 3 + 1 = 6 * h - 2 by omega] at hlbG
  exact ⟨htree, hleaves, hMT, hsharp, hconnG, hbipG, hmaxG, hlbG.2.1,
    by have h2 := hlbG.2.2; change _ ≤ deficiency G + _ + _ at h2; omega⟩

private lemma h_32 {V : Type*} (G : SimpleGraph V) (c : V → V → ℤ)
    (hsym : ∀ u v, G.Adj u v → c u v = c v u) :
    ∃ f : Sym2 V → ℤ, ∀ u v, G.Adj u v → f s(u, v) = c u v := by
  classical
  refine ⟨Sym2.lift ⟨fun u v => if G.Adj u v then c u v else 0, fun u v => by
    dsimp; by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm, hsym u v h]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]⟩,
    fun u v h => if_pos h⟩
open Finset in
private lemma fld_Icc (a b : ℤ) (hab : a ≤ b) :
    finsetLocalDef (Finset.Icc a b) = 0 := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.2 hab
  have hmin : (Finset.Icc a b).min' hne = a := le_antisymm
    (Finset.min'_le _ a (mem_Icc.2 ⟨le_rfl, hab⟩))
    (mem_Icc.1 (Finset.min'_mem _ hne)).1
  have hmax : (Finset.Icc a b).max' hne = b := le_antisymm
    (mem_Icc.1 (Finset.max'_mem _ hne)).2
    (Finset.le_max' _ b (mem_Icc.2 ⟨hab, le_rfl⟩))
  simp [finsetLocalDef, hne, hmin, hmax, Int.card_Icc]; omega
open Finset in
private lemma h_58 (a b c d : ℤ) (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) :
    finsetLocalDef (Finset.Icc a b ∪ Finset.Icc c d) = (c - b - 1).toNat := by
  let S := Finset.Icc a b ∪ Finset.Icc c d
  have hne : S.Nonempty := ⟨a, mem_union_left _ (mem_Icc.2 ⟨le_rfl, hab⟩)⟩
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc c d) :=
    disjoint_left.2 fun x h1 h2 => by
    have := mem_Icc.1 h1; have := mem_Icc.1 h2; omega
  have hmin : S.min' hne = a := le_antisymm
    (Finset.min'_le _ a (mem_union_left _ (mem_Icc.2 ⟨le_rfl, hab⟩)))
    (by rcases mem_union.1 (S.min'_mem hne) with h | h <;>
        (have := mem_Icc.1 h; omega))
  have hmax : S.max' hne = d := le_antisymm
    (by rcases mem_union.1 (S.max'_mem hne) with h | h <;>
        (have := mem_Icc.1 h; omega))
    (Finset.le_max' _ d (mem_union_right _ (mem_Icc.2 ⟨hcd, le_rfl⟩)))
  have hcard : S.card = (b + 1 - a).toNat + (d + 1 - c).toNat := by
    rw [card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Icc]
  change finsetLocalDef S = _; rw [finsetLocalDef, dif_pos hne, hmin, hmax, hcard]; omega
private lemma h_19 (a b : ℤ) (hab : a < b) :
    finsetLocalDef ({a, b} : Finset ℤ) = (b - a - 1).toNat := by
  simpa using h_58 a a b b le_rfl hab le_rfl
open Finset in
private lemma h_59 (a b c : ℤ) (hab : a < b) (hbc : b < c) :
    finsetLocalDef ({a, b, c} : Finset ℤ) = (c - a - 2).toNat := by
  let S : Finset ℤ := {a, b, c}
  have hne : S.Nonempty := ⟨a, by simp [S]⟩
  have hmin : S.min' hne = a := le_antisymm (S.min'_le a (by simp [S]))
    (by have hm : S.min' hne ∈ ({a, b, c} : Finset ℤ) := S.min'_mem hne
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with hm | hm | hm <;> omega)
  have hmax : S.max' hne = c := le_antisymm
    (by have hm : S.max' hne ∈ ({a, b, c} : Finset ℤ) := S.max'_mem hne
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with hm | hm | hm <;> omega)
    (S.le_max' c (by simp [S]))
  have hcard : S.card = 3 := by
    rw [card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  change finsetLocalDef S = _; rw [finsetLocalDef, dif_pos hne, hmin, hmax, hcard]; omega
open Finset SimpleGraph in
private lemma h_54 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : Sym2 V → ℤ)
    (hcard : ∀ v : V, (incidentColorFinset G f v).card = G.degree v) :
    IsProperEdgeColoring G f := by
  classical
  rw [h_02]
  intro v u₁ u₂ h₁ h₂ hne heq
  have hsub : (G.neighborFinset v).image (fun u => f s(v, u)) =
      ((G.neighborFinset v).erase u₂).image (fun u => f s(v, u)) := by
    ext c; simp only [mem_image, mem_erase]
    refine ⟨fun ⟨u, hu, hcu⟩ => ?_, fun ⟨u, ⟨_, hu⟩, hcu⟩ => ⟨u, hu, hcu⟩⟩
    by_cases hu₂ : u = u₂
    · exact ⟨u₁, ⟨hne, (G.mem_neighborFinset v u₁).2 h₁⟩, heq.trans (hu₂ ▸ hcu)⟩
    · exact ⟨u, ⟨hu₂, hu⟩, hcu⟩
  have hc := hcard v
  rw [incidentColorFinset, hsub] at hc
  have hle := card_image_le (s := (G.neighborFinset v).erase u₂) (f := fun u => f s(v, u))
  rw [card_erase_of_mem ((mem_neighborFinset ..).2 h₂),
    card_neighborFinset_eq_degree] at hle
  have hpos : 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.2 ⟨u₁, (mem_neighborFinset ..).2 h₁⟩
  omega
private lemma h_77 (r : ℕ) (hr : 5 ≤ r) : weakLocalDef (malafiejskiGraph r) ≤ 1 := by
  let G := malafiejskiGraph r
  let V := Fin 4 ⊕ (Fin 3 × Fin r)
  let s := r - 4; let col : Fin 4 → Fin 3 × Fin r → ℤ := fun h ⟨g, j⟩ =>
    if g.1 = 0 then
      let base : ℤ := if j.1 < s then 1 + 2 * j.1 else 2 * s + 1 + (j.1 - s)
      if h.1 = 0 then base else if h.1 = 2 then base + 1 else base + 2
    else if g.1 = 1 then
      if j.1 < s then
        if h.1 = 0 then 2 + 2 * j.1 else if h.1 = 2 then 3 + 2 * j.1 else 4 + 2 * j.1
      else
        let t : ℤ := j.1 - s
        if h.1 = 3 then 2 * r - 4 + t else if h.1 = 0 then 2 * r - 3 + t else 2 * r - 2 + t
    else
      if h.1 = 1 then 2 * r - 1 + j.1 else if h.1 = 3 then 2 * r + j.1 else 2 * r + 1 + j.1
  let c : V → V → ℤ := fun x y =>
    match x, y with
    | Sum.inl h, Sum.inr p => col h p
    | Sum.inr p, Sum.inl h => col h p
    | _, _ => 0
  rcases h_32 G c (fun x y _ => by cases x <;> cases y <;> rfl) with ⟨f, hf_eq⟩
  have hC0 : incidentColors G f (Sum.inl 0) = {z : ℤ | 1 ≤ z ∧ z ≤ 3 * r} := by
    ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with _ | ⟨g, j⟩
      · exact hx.elim
      · rw [hf_eq _ _ hx]; dsimp [c, col, s]; have := g.2; have := j.2; split_ifs <;> omega
    · intro ⟨h1, h2⟩; by_cases hle1 : z ≤ 2 * s
      · by_cases hp : z % 2 = 1
        · let j : Fin r := ⟨((z - 1) / 2).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 0) (Sum.inr (0, j)) := Or.inl rfl; exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col, j]; rw [if_pos (by omega)]; omega⟩
        · let j : Fin r := ⟨((z - 2) / 2).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 0) (Sum.inr (1, j)) := Or.inl rfl; exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
      · by_cases hle2 : z ≤ 2 * r - 4
        · let j : Fin r := ⟨s + (z - 2 * s - 1).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 0) (Sum.inr (0, j)) := Or.inl rfl; exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
        · by_cases hle3 : z ≤ 2 * r
          · let j : Fin r := ⟨s + (z - (2 * r - 3)).toNat, by omega⟩
            have hadj : G.Adj (Sum.inl 0) (Sum.inr (1, j)) := Or.inl rfl; exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
          · let j : Fin r := ⟨(z - 2 * r - 1).toNat, by omega⟩
            have hadj : G.Adj (Sum.inl 0) (Sum.inr (2, j)) := Or.inl rfl
            exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp only [c, col, j]; omega⟩
  have hC2 : incidentColors G f (Sum.inl 2) = {z : ℤ | 2 ≤ z ∧ z ≤ 2 * r + 1} := by
    ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with _ | ⟨g, j⟩
      · exact hx.elim
      · rw [hf_eq _ _ hx]; have hg : g.1 = 0 ∨ g.1 = 1 := by
          change (2 : ℕ) = 0 ∨ 2 = g.1 + 1 ∨ 2 = (g.1 + 1) % 3 + 1 at hx; have := g.2; omega
        dsimp [c, col, s]; have := j.2; rcases hg with hg | hg <;> simp [hg] <;>
          split_ifs <;> omega
    · intro ⟨h1, h2⟩; by_cases hle1 : z ≤ 2 * s + 1
      · by_cases hp : z % 2 = 0
        · let j : Fin r := ⟨((z - 2) / 2).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 2) (Sum.inr (0, j)) := Or.inr (Or.inr rfl); exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
        · let j : Fin r := ⟨((z - 3) / 2).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 2) (Sum.inr (1, j)) := Or.inr (Or.inl rfl); exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
      · by_cases hle2 : z ≤ 2 * r - 3
        · let j : Fin r := ⟨s + (z - 2 * s - 2).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 2) (Sum.inr (0, j)) := Or.inr (Or.inr rfl); exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
        · let j : Fin r := ⟨s + (z - (2 * r - 2)).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 2) (Sum.inr (1, j)) := Or.inr (Or.inl rfl); exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
  have hC1 : incidentColors G f (Sum.inl 1) =
      {z : ℤ | (∃ t : ℤ, 0 ≤ t ∧ t < s ∧ z = 3 + 2 * t) ∨ (2 * s + 3 ≤ z ∧ z ≤ 3 * r - 2)} := by
    ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with _ | ⟨g, j⟩
      · exact hx.elim
      · rw [hf_eq _ _ hx]; have hg : g.1 = 0 ∨ g.1 = 2 := by
          change (1 : ℕ) = 0 ∨ 1 = g.1 + 1 ∨ 1 = (g.1 + 1) % 3 + 1 at hx; have := g.2; omega
        rcases hg with hg | hg
        · dsimp [c, col]; simp only [hg, ↓reduceIte]; by_cases hjs : j.1 < s
          · exact Or.inl ⟨j.1, Nat.cast_nonneg _, by exact_mod_cast hjs, by simp [hjs]; omega⟩
          · exact Or.inr (by simp [hjs]; have := j.2; omega)
        · dsimp [c, col]; have := j.2; exact Or.inr (by simp [hg]; omega)
    · rintro (⟨t, ht0, hts, rfl⟩ | ⟨h1, h2⟩)
      · let j : Fin r := ⟨t.toNat, by omega⟩
        have hadj : G.Adj (Sum.inl 1) (Sum.inr (0, j)) := Or.inr (Or.inl rfl); exact ⟨_, hadj, by
          rw [hf_eq _ _ hadj]; dsimp only [c, col, j]; rw [if_pos (by omega)]; omega⟩
      · by_cases hm : z ≤ 2 * r - 2
        · let j : Fin r := ⟨s + (z - 2 * s - 3).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 1) (Sum.inr (0, j)) := Or.inr (Or.inl rfl); exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
        · let j : Fin r := ⟨(z - (2 * r - 1)).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 1) (Sum.inr (2, j)) := Or.inr (Or.inr rfl)
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp only [c, col, j]; omega⟩
  have hC3 : incidentColors G f (Sum.inl 3) =
      {z : ℤ | (∃ t : ℤ, 0 ≤ t ∧ t < s ∧ z = 4 + 2 * t) ∨ (2 * s + 4 ≤ z ∧ z ≤ 3 * r - 1)} := by
    ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with _ | ⟨g, j⟩
      · exact hx.elim
      · rw [hf_eq _ _ hx]; have hg : g.1 = 1 ∨ g.1 = 2 := by
          change (3 : ℕ) = 0 ∨ 3 = g.1 + 1 ∨ 3 = (g.1 + 1) % 3 + 1 at hx; have := g.2; omega
        rcases hg with hg | hg
        · dsimp [c, col]; simp only [show (1 : ℕ) ≠ 0 by omega, hg, ↓reduceIte]
          by_cases hjs : j.1 < s
          · exact Or.inl ⟨j.1, Nat.cast_nonneg _, by exact_mod_cast hjs, by simp [hjs]⟩
          · exact Or.inr (by simp [hjs]; have := j.2; omega)
        · dsimp [c, col]; have := j.2; exact Or.inr (by simp [hg]; omega)
    · rintro (⟨t, ht0, hts, rfl⟩ | ⟨h1, h2⟩)
      · let j : Fin r := ⟨t.toNat, by omega⟩
        have hadj : G.Adj (Sum.inl 3) (Sum.inr (1, j)) := Or.inr (Or.inr rfl)
        exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col, j]; split_ifs <;> omega⟩
      · by_cases hm : z ≤ 2 * r - 1
        · let j : Fin r := ⟨s + (z - (2 * r - 4)).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 3) (Sum.inr (1, j)) := Or.inr (Or.inr rfl); exact ⟨_, hadj, by
            rw [hf_eq _ _ hadj]; dsimp only [c, col]
            by_cases hjs : j.1 < s <;>
              (simp only [hjs, ↓reduceIte]; dsimp only [j] at hjs ⊢; omega)⟩
        · let j : Fin r := ⟨(z - 2 * r).toNat, by omega⟩
          have hadj : G.Adj (Sum.inl 3) (Sum.inr (2, j)) := Or.inr (Or.inl rfl)
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp only [c, col, j]; omega⟩
  have hprop : IsProperEdgeColoring G f := by
    rw [h_02]; intro v u₁ u₂ h₁ h₂ hne heq; rcases v with h | ⟨g, j⟩
    · rcases u₁ with _ | ⟨g₁, j₁⟩
      · exact h₁.elim
      rcases u₂ with _ | ⟨g₂, j₂⟩
      · exact h₂.elim
      rw [hf_eq _ _ h₁, hf_eq _ _ h₂] at heq; apply hne; congr 1; have : g₁ = g₂ ∧ j₁ = j₂ := by
        have hj1 := j₁.2; have hj2 := j₂.2; have _ : s = r - 4 := rfl
        rcases h with ⟨hv, hlt⟩; rcases g₁ with ⟨v₁, l₁⟩; rcases g₂ with ⟨v₂, l₂⟩
        change hv = 0 ∨ hv = v₁ + 1 ∨ hv = (v₁ + 1) % 3 + 1 at h₁
        change hv = 0 ∨ hv = v₂ + 1 ∨ hv = (v₂ + 1) % 3 + 1 at h₂
        have hval (v : ℕ) (lv : v < 3) (j : Fin r)
            (ha : hv = 0 ∨ hv = v + 1 ∨ hv = (v + 1) % 3 + 1) (z : ℤ)
            (hz : z = col ⟨hv, hlt⟩ (⟨v, lv⟩, j)) :
            (v = 0 ∧ hv ≠ 3 ∧
              (j.1 < s ∧ z = (if hv = 0 then 1 else if hv = 2 then 2 else 3) + 2 * (j.1 : ℤ) ∨
                s ≤ j.1 ∧
                  z = (if hv = 0 then -3 else if hv = 2 then -2 else -1) + (r : ℤ) + j.1)) ∨
            (v = 1 ∧ hv ≠ 1 ∧
              (j.1 < s ∧ z = (if hv = 0 then 2 else if hv = 2 then 3 else 4) + 2 * (j.1 : ℤ) ∨
                s ≤ j.1 ∧ z = (if hv = 3 then 0 else if hv = 0 then 1 else 2) + (r : ℤ) + j.1)) ∨
            (v = 2 ∧ hv ≠ 2 ∧
              z = (if hv = 1 then -1 else if hv = 3 then 0 else 1) + 2 * (r : ℤ) + j.1) := by
          dsimp only [col] at hz; rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
          · refine Or.inl ⟨rfl, by omega, ?_⟩; by_cases hj : j.1 < s
            · exact Or.inl ⟨hj, by simp only [↓reduceIte, hj] at hz; split_ifs at hz ⊢ <;> omega⟩
            · exact Or.inr ⟨by omega, by
                simp only [↓reduceIte, hj] at hz; split_ifs at hz ⊢ <;> omega⟩
          · refine Or.inr (Or.inl ⟨rfl, by omega, ?_⟩); by_cases hj : j.1 < s
            · exact Or.inl ⟨hj, by
                simp only [one_ne_zero, ↓reduceIte, hj] at hz; split_ifs at hz ⊢ <;> omega⟩
            · exact Or.inr ⟨by omega, by
                simp only [one_ne_zero, ↓reduceIte, hj] at hz; split_ifs at hz ⊢ <;> omega⟩
          · exact Or.inr (Or.inr ⟨rfl, by omega, by
              simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at hz
              split_ifs at hz ⊢ <;> omega⟩)
        dsimp only [c] at heq; have p1 := hval v₁ l₁ j₁ h₁ _ rfl; have p2 := hval v₂ l₂ j₂ h₂ _ heq
        have hp : v₁ = v₂ ∧ j₁.1 = j₂.1 := by
          rcases (by omega : hv = 0 ∨ hv = 1 ∨ hv = 2 ∨ hv = 3) with rfl | rfl | rfl | rfl <;>
            (simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              Nat.reduceEqDiff] at p1 p2; omega)
        exact ⟨Fin.ext hp.1, Fin.ext hp.2⟩
      exact Prod.ext this.1 this.2
    · rcases u₁ with k₁ | _
      swap
      · exact h₁.elim
      rcases u₂ with k₂ | _
      swap
      · exact h₂.elim
      rw [hf_eq _ _ h₁, hf_eq _ _ h₂] at heq; apply hne; congr 1
      have _ : s = r - 4 := rfl; have _ := k₁.2; have _ := k₂.2; rcases g with ⟨gv, gl⟩
      change k₁.1 = 0 ∨ k₁.1 = gv + 1 ∨ k₁.1 = (gv + 1) % 3 + 1 at h₁
      change k₂.1 = 0 ∨ k₂.1 = gv + 1 ∨ k₂.1 = (gv + 1) % 3 + 1 at h₂; dsimp only [c, col] at heq
      rcases (by omega : gv = 0 ∨ gv = 1 ∨ gv = 2) with rfl | rfl | rfl <;>
        simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at heq <;>
        exact Fin.ext (by split_ifs at heq <;> omega)
  refine h_44 G hprop fun x => ?_
  rcases x with h | ⟨g, j⟩
  · rcases h with ⟨hv, hlt⟩
    rcases (by omega : hv = 0 ∨ hv = 1 ∨ hv = 2 ∨ hv = 3) with rfl | rfl | rfl | rfl
    · change SetWeakLocalDefLe (incidentColors G f (Sum.inl 0)) 1
      rw [hC0]; intro a ha b hb y hay hyb
      exact ⟨y, ⟨le_trans ha.1 hay, le_trans (by omega) hb.2⟩, le_rfl, by omega⟩
    · change SetWeakLocalDefLe (incidentColors G f (Sum.inl 1)) 1
      rw [hC1]; intro a ha b hb y hay hyb; have _ : s = r - 4 := rfl
      have halo : 3 ≤ a := by rcases ha with ⟨t, _, _, rfl⟩ | _ <;> omega
      have hbhi : b ≤ 3 * r - 2 := by rcases hb with ⟨t, _, _, rfl⟩ | _ <;> omega
      by_cases hy : 2 * s + 3 ≤ y + 1
      · exact ⟨max y (2 * s + 3), Or.inr ⟨le_max_right .., by omega⟩, le_max_left .., by omega⟩
      · let t : ℤ := if y % 2 ≠ 0 then (y - 3) / 2 else (y - 2) / 2
        have ht : 0 ≤ t ∧ t < s ∧ y ≤ 3 + 2 * t ∧ 3 + 2 * t ≤ y + 1 := by
          dsimp only [t]; split_ifs <;> omega
        exact ⟨3 + 2 * t, Or.inl ⟨t, ht.1, ht.2.1, rfl⟩, ht.2.2.1, ht.2.2.2⟩
    · change SetWeakLocalDefLe (incidentColors G f (Sum.inl 2)) 1
      rw [hC2]; intro a ha b hb y hay hyb
      exact ⟨y, ⟨le_trans ha.1 hay, le_trans (by omega) hb.2⟩, le_rfl, by omega⟩
    · change SetWeakLocalDefLe (incidentColors G f (Sum.inl 3)) 1
      rw [hC3]; intro a ha b hb y hay hyb; have _ : s = r - 4 := rfl
      have halo : 4 ≤ a := by rcases ha with ⟨t, _, _, rfl⟩ | _ <;> omega
      have hbhi : b ≤ 3 * r - 1 := by rcases hb with ⟨t, _, _, rfl⟩ | _ <;> omega
      by_cases hy : 2 * s + 4 ≤ y + 1
      · exact ⟨max y (2 * s + 4), Or.inr ⟨le_max_right .., by omega⟩, le_max_left .., by omega⟩
      · let t : ℤ := if y % 2 = 0 then (y - 4) / 2 else (y - 3) / 2
        have ht : 0 ≤ t ∧ t < s ∧ y ≤ 4 + 2 * t ∧ 4 + 2 * t ≤ y + 1 := by
          dsimp only [t]; split_ifs <;> omega
        exact ⟨4 + 2 * t, Or.inl ⟨t, ht.1, ht.2.1, rfl⟩, ht.2.2.1, ht.2.2.2⟩
  · have mkI (gv : ℕ) (gl : gv < 3) (b₀ : ℤ) (k₀ k₁ k₂ : Fin 4)
        (h0 : col k₀ (⟨gv, gl⟩, j) = b₀) (h1 : col k₁ (⟨gv, gl⟩, j) = b₀ + 1)
        (h2 : col k₂ (⟨gv, gl⟩, j) = b₀ + 2)
        (a0 : G.Adj (Sum.inr (⟨gv, gl⟩, j)) (Sum.inl k₀))
        (a1 : G.Adj (Sum.inr (⟨gv, gl⟩, j)) (Sum.inl k₁))
        (a2 : G.Adj (Sum.inr (⟨gv, gl⟩, j)) (Sum.inl k₂))
        (hbd : ∀ h : Fin 4, G.Adj (Sum.inr (⟨gv, gl⟩, j)) (Sum.inl h) →
          b₀ ≤ col h (⟨gv, gl⟩, j) ∧ col h (⟨gv, gl⟩, j) ≤ b₀ + 2) :
        SetWeakLocalDefLe (incidentColors G f (Sum.inr (⟨gv, gl⟩, j))) 1 := by
      have heq : incidentColors G f (Sum.inr (⟨gv, gl⟩, j)) = {z | b₀ ≤ z ∧ z ≤ b₀ + 2} := by
        ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
        · rintro ⟨h | _, hw, rfl⟩
          · rw [hf_eq _ _ hw]; exact hbd h hw
          · exact hw.elim
        · intro ⟨l1, l2⟩; rcases (by omega : z = b₀ ∨ z = b₀ + 1 ∨ z = b₀ + 2) with rfl | rfl | rfl
          · exact ⟨Sum.inl k₀, a0, by rw [hf_eq _ _ a0]; exact h0⟩
          · exact ⟨Sum.inl k₁, a1, by rw [hf_eq _ _ a1]; exact h1⟩
          · exact ⟨Sum.inl k₂, a2, by rw [hf_eq _ _ a2]; exact h2⟩
      rw [heq]; exact fun a ha b hb y hay hyb =>
        ⟨y, ⟨le_trans ha.1 hay, le_trans (by omega) hb.2⟩, le_rfl, by omega⟩
    have hadj_mk (gv : ℕ) (gl : gv < 3) (k : Fin 4)
        (hk : k.1 = 0 ∨ k.1 = gv + 1 ∨ k.1 = (gv + 1) % 3 + 1) :
        G.Adj (Sum.inr (⟨gv, gl⟩, j)) (Sum.inl k) := hk
    rcases g with ⟨gv, gl⟩; rcases (by omega : gv = 0 ∨ gv = 1 ∨ gv = 2) with rfl | rfl | rfl
    · refine mkI 0 gl (if j.1 < s then 1 + 2 * (j.1 : ℤ) else 2 * s + 1 + (j.1 - s)) 0 2 1
        (by dsimp [col]) (by dsimp [col]) (by dsimp [col])
        (hadj_mk 0 gl 0 (by omega)) (hadj_mk 0 gl 2 (by omega)) (hadj_mk 0 gl 1 (by omega))
        fun h hh => by change h.1 = 0 ∨ _ at hh; dsimp [col]; split_ifs <;> omega
    · by_cases hjs : j.1 < s
      · refine mkI 1 gl (2 + 2 * (j.1 : ℤ)) 0 2 3
          (by dsimp [col]; rw [if_pos hjs]) (by dsimp [col]; rw [if_pos hjs]; omega)
          (by dsimp [col]; rw [if_pos hjs]; omega) (hadj_mk 1 gl 0 (by omega))
          (hadj_mk 1 gl 2 (by omega)) (hadj_mk 1 gl 3 (by omega))
          fun h hh => by change h.1 = 0 ∨ _ at hh; dsimp [col]; split_ifs <;> omega
      · refine mkI 1 gl (2 * (r : ℤ) - 4 + (j.1 - s)) 3 0 2
          (by dsimp [col]; rw [if_neg hjs]) (by dsimp [col]; rw [if_neg hjs]; omega)
          (by dsimp [col]; rw [if_neg hjs]; omega) (hadj_mk 1 gl 3 (by omega))
          (hadj_mk 1 gl 0 (by omega)) (hadj_mk 1 gl 2 (by omega))
          fun h hh => by change h.1 = 0 ∨ _ at hh; dsimp [col]; split_ifs <;> omega
    · refine mkI 2 gl (2 * (r : ℤ) - 1 + j.1) 1 3 0
        (by dsimp [col]) (by dsimp [col]; omega) (by dsimp [col]; omega)
        (hadj_mk 2 gl 1 (by omega)) (hadj_mk 2 gl 3 (by omega)) (hadj_mk 2 gl 0 (by omega))
        fun h hh => by change h.1 = 0 ∨ _ at hh; dsimp [col]; split_ifs <;> omega

open Finset in
open SimpleGraph in
/-- **Exact deficiency triple of Malafiejski's rosette `Delta_{r, r, r}`**: for every `r >= 5`,
`def(malafiejskiGraph r) = r - 4`, `def_loc(malafiejskiGraph r) = (r - 2) / 3`
(`= ceil((r - 4) / 3)`), and `def_wloc(malafiejskiGraph r) = 1`. -/
theorem malafiejski_exact_deficiency_triple (r : ℕ) (hr : 5 ≤ r) :
    deficiency (malafiejskiGraph r) = r - 4 ∧
    localDef (malafiejskiGraph r) = (r - 2) / 3 ∧
    weakLocalDef (malafiejskiGraph r) = 1 := by
  classical
  let G := malafiejskiGraph r
  let V := Fin 4 ⊕ (Fin 3 × Fin r)
  have hdeg_hub : G.degree (Sum.inl 0) = 3 * r ∧
      ∀ h : Fin 4, h ≠ 0 → G.degree (Sum.inl h) = 2 * r := by
    refine ⟨?_, fun h hh => ?_⟩
    · rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inl 0) =
          univ.image (fun p : Fin 3 × Fin r => (Sum.inr p : V)) := by
        ext x; rw [G.mem_neighborFinset]; cases x <;> simp [G, malafiejskiGraph]
      rw [this, card_image_of_injective _ Sum.inr_injective]; simp
    · rw [← card_neighborFinset_eq_degree]
      let g₁ : Fin 3 := ⟨h.1 - 1, by have := h.2; have := Fin.val_ne_of_ne hh; omega⟩
      let g₂ : Fin 3 := ⟨(h.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hg12 : g₁ ≠ g₂ := fun he => by
        have := Fin.mk.inj he; have := h.2; have := Fin.val_ne_of_ne hh; omega
      have : G.neighborFinset (Sum.inl h) = (univ.image fun j : Fin r => (Sum.inr (g₁, j) : V)) ∪
          (univ.image fun j : Fin r => (Sum.inr (g₂, j) : V)) := by
        ext x; rcases x with h' | ⟨g, j⟩
        · refine ⟨fun h => ((G.mem_neighborFinset ..).1 h).elim, fun h => ?_⟩
          rcases mem_union.1 h with h | h <;> rcases mem_image.1 h with ⟨_, _, h⟩ <;> nomatch h
        · rw [mem_neighborFinset]; simp only [G, malafiejskiGraph, mem_union,
            mem_image, mem_univ, true_and, Sum.inr.injEq, Prod.mk.injEq,
            exists_eq_right, g₁, g₂]
          have := h.2; have := Fin.val_ne_of_ne hh; have := g.2; constructor
          · intro hm; rcases hm with hm | hm | hm
            · omega
            · exact Or.inl (Fin.ext (by dsimp; omega))
            · exact Or.inr (Fin.ext (by dsimp; omega))
          · rintro (hg | hg) <;> (have := congrArg Fin.val hg; dsimp at this; omega)
      rw [this, card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => by
          rcases mem_image.1 h1 with ⟨j₁, _, rfl⟩; rcases mem_image.1 h2 with ⟨j₂, _, he⟩
          exact hg12 (Prod.mk.inj (Sum.inr.inj he)).1.symm),
        card_image_of_injective _ (fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2),
        card_image_of_injective _ (fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2),
        card_fin, two_mul]
  have hdeg_v : ∀ p : Fin 3 × Fin r, G.degree (Sum.inr p) = 3 := fun ⟨g, j⟩ => by
    rw [← card_neighborFinset_eq_degree]; let h₁ : Fin 4 := ⟨g.1 + 1, by omega⟩
    let h₂ : Fin 4 := ⟨(g.1 + 1) % 3 + 1, by omega⟩
    have heq : G.neighborFinset (Sum.inr (g, j)) = {Sum.inl 0, Sum.inl h₁, Sum.inl h₂} := by
      ext x; rcases x with h | p'
      · rw [mem_neighborFinset]; simp only [G, malafiejskiGraph, mem_insert,
          mem_singleton, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, h₁, h₂]
      · exact ⟨fun h => ((G.mem_neighborFinset ..).1 h).elim, fun h => by
          simp only [mem_insert, mem_singleton] at h; rcases h with h | h | h <;> nomatch h⟩
    rw [heq, card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, Fin.ext_iff, Fin.val_zero, h₁, h₂]
        omega),
      card_pair (by
        intro he; have hv : g.1 + 1 = (g.1 + 1) % 3 + 1 := congrArg Fin.val (Sum.inl.inj he)
        have _ := g.2; omega)]
  have hlb_any : ∀ f : Sym2 V → ℤ, IsProperEdgeColoring G f →
      ∃ (p₁ p₂ : Fin 3 × Fin r) (h : Fin 4), p₁ ≠ p₂ ∧ h ≠ 0 ∧
        r - 4 ≤ finsetLocalDef (incidentColorFinset G f (Sum.inr p₁)) +
          finsetLocalDef (incidentColorFinset G f (Sum.inl h)) +
          finsetLocalDef (incidentColorFinset G f (Sum.inr p₂)) := by
    intro f hf; let S0 := incidentColorFinset G f (Sum.inl 0)
    have hS0c : S0.card = 3 * r := by rw [card_icf G hf, hdeg_hub.1]
    have hne : S0.Nonempty := card_pos.1 (by omega)
    rcases (h_40 G f (Sum.inl 0) _).1 (S0.min'_mem hne) with ⟨x₁, hx₁, hmin⟩
    rcases (h_40 G f (Sum.inl 0) _).1 (S0.max'_mem hne) with ⟨x₂, hx₂, hmax⟩
    obtain ⟨p₁, rfl⟩ : ∃ p, x₁ = Sum.inr p := by rcases x₁ with _ | p; exacts [hx₁.elim, ⟨p, rfl⟩]
    obtain ⟨p₂, rfl⟩ : ∃ p, x₂ = Sum.inr p := by rcases x₂ with _ | p; exacts [hx₂.elim, ⟨p, rfl⟩]
    have hgap : (3 * r : ℤ) - 1 ≤ f s(Sum.inl 0, Sum.inr p₂) - f s(Sum.inl 0, Sum.inr p₁) := by
      rw [hmin, hmax]
      have hc := card_le_card (show S0 ⊆ Finset.Icc (S0.min' hne) (S0.max' hne) from
        fun c hc => mem_Icc.2 ⟨S0.min'_le c hc, S0.le_max' c hc⟩)
      rw [Int.card_Icc, hS0c] at hc; have := S0.min'_le _ (S0.max'_mem hne); omega
    have hp12 : p₁ ≠ p₂ := fun he => by subst he; omega
    have hcommon : ∃ h : Fin 4, h ≠ 0 ∧ G.Adj (Sum.inl h) (Sum.inr p₁) ∧
        G.Adj (Sum.inl h) (Sum.inr p₂) := by
      rcases p₁ with ⟨g₁, j₁⟩; rcases p₂ with ⟨g₂, j₂⟩
      fin_cases g₁ <;> fin_cases g₂
      · exact ⟨1, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨2, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨1, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨2, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨2, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨3, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨1, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨3, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
      · exact ⟨3, by simp, by dsimp [G, malafiejskiGraph]; omega,
        by dsimp [G, malafiejskiGraph]; omega⟩
    rcases hcommon with ⟨h, hh0, ha₁, ha₂⟩; have hvsp : ∀ v u w, G.Adj v u → G.Adj v w →
        f s(v, w) - f s(v, u) ≤
          (G.degree v : ℤ) + (finsetLocalDef (incidentColorFinset G f v) : ℤ) - 1 := by
      intro v u w hu hw; let A := incidentColorFinset G f v
      have huA := (h_40 G f v _).2 ⟨u, hu, rfl⟩; have hwA := (h_40 G f v _).2 ⟨w, hw, rfl⟩
      have hneA : A.Nonempty := ⟨_, huA⟩
      have hge : A.max' hneA - A.min' hneA + 1 - A.card ≤ (finsetLocalDef A : ℤ) := by
        rw [finsetLocalDef, dif_pos hneA]; omega
      have _ := A.min'_le _ huA; have _ := A.le_max' _ hwA; rw [card_icf G hf v] at hge; linarith
    have s1 := hvsp (Sum.inr p₁) (Sum.inl 0) (Sum.inl h) hx₁.symm ha₁.symm
    have s2 := hvsp (Sum.inl h) (Sum.inr p₁) (Sum.inr p₂) ha₁ ha₂
    have s3 := hvsp (Sum.inr p₂) (Sum.inl h) (Sum.inl 0) ha₂.symm hx₂.symm
    rw [hdeg_v p₁] at s1; rw [hdeg_hub.2 h hh0] at s2; rw [hdeg_v p₂] at s3
    have e1 : f s(Sum.inl 0, Sum.inr p₁) = f s(Sum.inr p₁, Sum.inl 0) := congrArg f Sym2.eq_swap
    have e2 : f s(Sum.inl 0, Sum.inr p₂) = f s(Sum.inr p₂, Sum.inl 0) := congrArg f Sym2.eq_swap
    have e3 : f s(Sum.inl h, Sum.inr p₁) = f s(Sum.inr p₁, Sum.inl h) := congrArg f Sym2.eq_swap
    have e4 : f s(Sum.inl h, Sum.inr p₂) = f s(Sum.inr p₂, Sum.inl h) := congrArg f Sym2.eq_swap
    exact ⟨p₁, p₂, h, hp12, hh0, by omega⟩
  have hdef_ge : r - 4 ≤ deficiency G := by
    rcases h_12 G with ⟨f, hf, hfd⟩
    rcases hlb_any f hf with ⟨p₁, p₂, h, hp12, _, hsum3⟩; rw [← hfd]
    let T : Finset V := {Sum.inr p₁, Sum.inl h, Sum.inr p₂}
    have hTs : ∑ v ∈ T, finsetLocalDef (incidentColorFinset G f v) =
        finsetLocalDef (incidentColorFinset G f (Sum.inr p₁)) +
          finsetLocalDef (incidentColorFinset G f (Sum.inl h)) +
          finsetLocalDef (incidentColorFinset G f (Sum.inr p₂)) := by
      dsimp only [T]; rw [sum_insert (by simp [V, hp12]), sum_pair (by simp [V]), add_assoc]
    exact hsum3.trans (hTs ▸ Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hloc_ge : (r - 2) / 3 ≤ localDef G := by
    rcases h_14 G with ⟨f, hf, hfl⟩; rcases hlb_any f hf with ⟨p₁, p₂, h, _, _, hsum3⟩
    have := hfl (Sum.inr p₁); have := hfl (Sum.inl h); have := hfl (Sum.inr p₂); omega
  have hshift : ∀ (s1 s3 : ℕ), s1 + s3 ≤ r - 4 → ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
        finsetLocalDef (incidentColorFinset G f (Sum.inl 0)) = 0 ∧
        finsetLocalDef (incidentColorFinset G f (Sum.inl 1)) = r - 4 - s1 - s3 ∧
        finsetLocalDef (incidentColorFinset G f (Sum.inl 2)) = 0 ∧
        finsetLocalDef (incidentColorFinset G f (Sum.inl 3)) = 0 ∧
        (∀ p : Fin 3 × Fin r, finsetLocalDef (incidentColorFinset G f (Sum.inr p)) =
          if p.1.1 = 0 then s1 else if p.1.1 = 1 then 0 else s3) := by
    intro s1 s3 hss; let col : Fin 4 → Fin 3 × Fin r → ℤ := fun h ⟨g, j⟩ =>
      if g.1 = 0 then
        if h.1 = 0 then 1 + j.1 else if h.1 = 2 then 2 + j.1 else 3 + s1 + j.1
      else if g.1 = 1 then
        if h.1 = 3 then r + j.1 else if h.1 = 0 then r + 1 + j.1 else r + 2 + j.1
      else
        if h.1 = 1 then 2 * r - 1 - s3 + j.1 else if h.1 = 3 then 2 * r + j.1
        else 2 * r + 1 + j.1
    let c : V → V → ℤ := fun x y =>
      match x, y with
      | Sum.inl h, Sum.inr p => col h p
      | Sum.inr p, Sum.inl h => col h p
      | _, _ => 0
    rcases h_32 G c (fun x y _ => by cases x <;> cases y <;> rfl) with ⟨f, hf_eq⟩
    have hS0 : incidentColorFinset G f (Sum.inl 0) = Finset.Icc (1 : ℤ) (3 * r) := by
      ext z; simp only [h_40, mem_Icc]; constructor
      · rintro ⟨x, hx, rfl⟩
        rcases x with h | ⟨g, j⟩
        · exact hx.elim
        · rw [hf_eq _ _ hx]; dsimp [c, col]; have := g.2; have := j.2; split_ifs <;> omega
      · intro ⟨hz1, hz2⟩; by_cases h1 : z ≤ r
        · refine ⟨Sum.inr (0, ⟨(z - 1).toNat, by omega⟩), by dsimp [G, malafiejskiGraph]; omega, ?_⟩
          rw [hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega)]; dsimp [c, col]; omega
        · by_cases h2 : z ≤ 2 * r
          · refine ⟨Sum.inr (1, ⟨(z - r - 1).toNat, by omega⟩),
            by dsimp [G, malafiejskiGraph]; omega, ?_⟩
            rw [hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega)]; dsimp [c, col]; omega
          · refine ⟨Sum.inr (2, ⟨(z - 2 * r - 1).toNat, by omega⟩),
              by dsimp [G, malafiejskiGraph]; omega, ?_⟩
            rw [hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega)]; dsimp [c, col]; omega
    have hS1 : incidentColorFinset G f (Sum.inl 1) = Finset.Icc (3 + (s1 : ℤ)) (r + 2 + s1) ∪
          Finset.Icc (2 * (r : ℤ) - 1 - s3) (3 * r - 2 - s3) := by
      ext z; simp only [h_40, mem_union, mem_Icc]; constructor
      · rintro ⟨x, hx, rfl⟩
        rcases x with h | ⟨g, j⟩
        · exact hx.elim
        · rw [hf_eq _ _ hx]; have hg : g.1 = 0 ∨ g.1 = 2 := by
            change (1 : ℕ) = 0 ∨ 1 = g.1 + 1 ∨ 1 = (g.1 + 1) % 3 + 1 at hx; have := g.2; omega
          rcases hg with hg0 | hg2
          · dsimp [c, col]; simp [hg0]; omega
          · dsimp [c, col]; simp [hg2]; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hadj : G.Adj (Sum.inl 1) (Sum.inr (0, ⟨(z - 3 - s1).toNat, by omega⟩)) := by
            dsimp only [G, malafiejskiGraph]; omega
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col]; omega⟩
        · have hadj : G.Adj (Sum.inl 1)
              (Sum.inr (2, ⟨(z - (2 * r - 1 - s3)).toNat, by omega⟩)) := by
            dsimp only [G, malafiejskiGraph]; omega
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col]; omega⟩
    have hS2 : incidentColorFinset G f (Sum.inl 2) = Finset.Icc (2 : ℤ) (2 * r + 1) := by
      ext z; simp only [h_40, mem_Icc]; constructor
      · rintro ⟨x, hx, rfl⟩
        rcases x with h | ⟨g, j⟩
        · exact hx.elim
        · rw [hf_eq _ _ hx]; have hg : g.1 = 0 ∨ g.1 = 1 := by
            change (2 : ℕ) = 0 ∨ 2 = g.1 + 1 ∨ 2 = (g.1 + 1) % 3 + 1 at hx; have := g.2; omega
          dsimp [c, col]; have := j.2; rcases hg with hg | hg <;> simp [hg] <;> omega
      · intro ⟨h1, h2⟩; by_cases hm : z ≤ r + 1
        · have hadj : G.Adj (Sum.inl 2) (Sum.inr (0, ⟨(z - 2).toNat, by omega⟩)) := by
            dsimp only [G, malafiejskiGraph]; omega
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col]; omega⟩
        · have hadj : G.Adj (Sum.inl 2) (Sum.inr (1, ⟨(z - r - 2).toNat, by omega⟩)) := by
            dsimp only [G, malafiejskiGraph]; omega
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col]; omega⟩
    have hS3 : incidentColorFinset G f (Sum.inl 3) = Finset.Icc (r : ℤ) (3 * r - 1) := by
      ext z; simp only [h_40, mem_Icc]; constructor
      · rintro ⟨x, hx, rfl⟩
        rcases x with h | ⟨g, j⟩
        · exact hx.elim
        · rw [hf_eq _ _ hx]; have hg : g.1 = 1 ∨ g.1 = 2 := by
            change (3 : ℕ) = 0 ∨ 3 = g.1 + 1 ∨ 3 = (g.1 + 1) % 3 + 1 at hx; have := g.2; omega
          dsimp [c, col]; have := j.2; rcases hg with hg | hg <;> simp [hg] <;> omega
      · intro ⟨h1, h2⟩; by_cases hm : z ≤ 2 * r - 1
        · have hadj : G.Adj (Sum.inl 3) (Sum.inr (1, ⟨(z - r).toNat, by omega⟩)) := by
            dsimp only [G, malafiejskiGraph]; omega
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col]; omega⟩
        · have hadj : G.Adj (Sum.inl 3) (Sum.inr (2, ⟨(z - 2 * r).toNat, by omega⟩)) := by
            dsimp only [G, malafiejskiGraph]; omega
          exact ⟨_, hadj, by rw [hf_eq _ _ hadj]; dsimp [c, col]; omega⟩
    have hSv : ∀ p : Fin 3 × Fin r, incidentColorFinset G f (Sum.inr p) = if p.1.1 = 0 then
          ({1 + (p.2.1 : ℤ), 2 + (p.2.1 : ℤ), 3 + (s1 : ℤ) + p.2.1} : Finset ℤ)
        else if p.1.1 = 1 then
          ({(r : ℤ) + p.2.1, (r : ℤ) + 1 + p.2.1, (r : ℤ) + 2 + p.2.1} : Finset ℤ)
        else
          ({2 * (r : ℤ) - 1 - s3 + p.2.1, 2 * (r : ℤ) + p.2.1,
            2 * (r : ℤ) + 1 + p.2.1} : Finset ℤ) := by
      rintro ⟨g, j⟩
      have hnb : G.neighborFinset (Sum.inr (g, j)) =
          {Sum.inl 0, Sum.inl ⟨g.1 + 1, by omega⟩, Sum.inl ⟨(g.1 + 1) % 3 + 1, by omega⟩} := by
        ext x; rw [G.mem_neighborFinset]; rcases x with h | q
        · simp only [G, malafiejskiGraph, mem_insert, mem_singleton, Sum.inl.injEq, Fin.ext_iff,
            Fin.val_zero]
        · exact ⟨False.elim, by simp⟩
      simp only [incidentColorFinset, hnb, Finset.image_insert, Finset.image_singleton]
      fin_cases g
      · rw [hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega),
          hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega),
            hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega)]
        dsimp [c, col]; ext z; simp; omega
      · rw [hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega),
          hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega),
            hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega)]
        dsimp [c, col]; ext z; simp; omega
      · rw [hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega),
          hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega),
            hf_eq _ _ (by dsimp [G, malafiejskiGraph]; omega)]
        dsimp [c, col]; ext z; simp; omega
    have hprop : IsProperEdgeColoring G f := h_54 G f fun x => by
      rcases x with h | p
      · fin_cases h
        · dsimp; rw [hS0, Int.card_Icc, hdeg_hub.1]; omega
        · dsimp; rw [hS1, card_union_of_disjoint (disjoint_left.2 fun z h1 h2 => by
              have _ := mem_Icc.1 h1; have _ := mem_Icc.1 h2; omega),
            Int.card_Icc, Int.card_Icc, hdeg_hub.2 1 (by simp)]; omega
        · dsimp; rw [hS2, Int.card_Icc, hdeg_hub.2 2 (by simp)]; omega
        · dsimp; rw [hS3, Int.card_Icc, hdeg_hub.2 3 (by simp)]; omega
      · rw [hSv p, hdeg_v p]; rcases p with ⟨g, j⟩
        fin_cases g <;>
          (dsimp; rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
            card_pair (by omega)])
    refine ⟨f, hprop, ?_, ?_, ?_, ?_, fun p => ?_⟩
    · rw [hS0]; exact fld_Icc _ _ (by omega)
    · rw [hS1, h_58 _ _ _ _ (by omega) (by omega) (by omega)]; omega
    · rw [hS2]; exact fld_Icc _ _ (by omega)
    · rw [hS3]; exact fld_Icc _ _ (by omega)
    · rw [hSv p]
      rcases p with ⟨g, j⟩; fin_cases g <;>
        (dsimp; rw [h_59 _ _ _ (by omega) (by omega)]; omega)
  have hdef_le : deficiency G ≤ r - 4 := by
    rcases hshift 0 0 (by omega) with ⟨f, hf, h0, h1, h2, h3, hv⟩; refine h_46 G hf (le_of_eq ?_)
    rw [Fintype.sum_sum_type, Fin.sum_univ_four, h0, h1, h2, h3,
      sum_eq_zero fun p _ => by rw [hv p]; split_ifs <;> rfl]
    omega
  have hloc_le : localDef G ≤ (r - 2) / 3 := by
    rcases hshift ((r - 2) / 3) ((r - 4) / 3) (by omega) with ⟨f, hf, h0, h1, h2, h3, hv⟩
    refine h_43 G hf fun x => ?_
    rcases x with h | p
    · fin_cases h
      · change finsetLocalDef (incidentColorFinset G f (Sum.inl 0)) ≤ _; rw [h0]; omega
      · change finsetLocalDef (incidentColorFinset G f (Sum.inl 1)) ≤ _; rw [h1]; omega
      · change finsetLocalDef (incidentColorFinset G f (Sum.inl 2)) ≤ _; rw [h2]; omega
      · change finsetLocalDef (incidentColorFinset G f (Sum.inl 3)) ≤ _; rw [h3]; omega
    · rw [hv p]; split_ifs <;> omega
  have hwloc_ge : 1 ≤ weakLocalDef G := by
    by_contra h0; have hint := (deficiency_hierarchy_and_zero_iff G).2.2.1.1 (by omega)
    have hd0 := (deficiency_hierarchy_and_zero_iff G).2.2.2.2.2 hint; omega
  have hwloc_le : weakLocalDef G ≤ 1 := h_77 r hr
  exact ⟨le_antisymm hdef_le hdef_ge, le_antisymm hloc_le hloc_ge, le_antisymm hwloc_le hwloc_ge⟩

open Finset in
private lemma hz_build {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q)
    [DecidableRel (hertzGraph p q).Adj]
    (hd_true : (hertzGraph p q).degree (Sum.inl true) = p * q)
    (fab : Fin p → ℤ) (fbc : Fin p → Fin q → ℤ) (hmono : StrictMono fab)
    (hbinj : ∀ i : Fin p, Function.Injective (fbc i) ∧ (∀ j : Fin q, fbc i j ≠ fab i) ∧
      ∀ j : Fin q, fbc i j ≠ (i.1 : ℤ) * q + 1 + j.1) :
    ∃ f : Sym2 (Bool ⊕ Fin p ⊕ (Fin p × Fin q)) → ℤ,
      IsProperEdgeColoring (hertzGraph p q) f ∧
      finsetLocalDef (incidentColorFinset (hertzGraph p q) f (Sum.inl true)) = 0 ∧
      finsetLocalDef (incidentColorFinset (hertzGraph p q) f (Sum.inl false)) =
        (fab ⟨p - 1, by omega⟩ - fab ⟨0, by omega⟩ + 1).toNat - p ∧
      (∀ i : Fin p, incidentColorFinset (hertzGraph p q) f (Sum.inr (Sum.inl i)) =
        insert (fab i) (univ.image (fbc i))) ∧
      (∀ i : Fin p, ∀ j : Fin q, finsetLocalDef
        (incidentColorFinset (hertzGraph p q) f (Sum.inr (Sum.inr (i, j)))) =
          (|fbc i j - ((i.1 : ℤ) * q + 1 + j.1)| - 1).toNat) := by
  let G := hertzGraph p q
  let V := Bool ⊕ Fin p ⊕ (Fin p × Fin q)
  let fdc : Fin p → Fin q → ℤ := fun i j => (i.1 : ℤ) * q + 1 + j.1
  let c : V → V → ℤ := fun x y =>
    match x, y with
    | Sum.inl false, Sum.inr (Sum.inl i) => fab i
    | Sum.inr (Sum.inl i), Sum.inl false => fab i
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (_, j)) => fbc i j
    | Sum.inr (Sum.inr (_, j)), Sum.inr (Sum.inl i) => fbc i j
    | Sum.inl true, Sum.inr (Sum.inr (i, j)) => fdc i j
    | Sum.inr (Sum.inr (i, j)), Sum.inl true => fdc i j
    | _, _ => 0
  rcases h_32 G c (fun x y h => by
    rcases x with (_ | _) | (i | ⟨i, j⟩) <;> rcases y with (_ | _) | (i' | ⟨i', j'⟩) <;>
      rfl) with ⟨f, hf_eq⟩
  have hfdc_inj : Function.Injective (fun ij : Fin p × Fin q => fdc ij.1 ij.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ he
    dsimp [fdc] at he; have hj1 : (j₁.1 : ℤ) < q := by exact_mod_cast j₁.2
    have hj2 : (j₂.1 : ℤ) < q := by exact_mod_cast j₂.2
    have hq0 : (0 : ℤ) ≤ q := Int.natCast_nonneg q
    have hi : (i₁.1 : ℤ) = i₂.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have := mul_le_mul_of_nonneg_right (show (i₁.1 : ℤ) + 1 ≤ i₂.1 by omega) hq0
        rw [add_mul, one_mul] at this; omega
      · have := mul_le_mul_of_nonneg_right (show (i₂.1 : ℤ) + 1 ≤ i₁.1 by omega) hq0
        rw [add_mul, one_mul] at this; omega
    have hj : (j₁.1 : ℤ) = j₂.1 := by rw [hi] at he; omega
    exact Prod.ext (Fin.ext (Int.ofNat.inj hi)) (Fin.ext (Int.ofNat.inj hj))
  have hprop : IsProperEdgeColoring G f := by
    rw [h_02]; intro v u₁ u₂ h₁ h₂ hne heq; rw [hf_eq _ _ h₁, hf_eq _ _ h₂] at heq
    rcases v with (_ | _) | (i | ⟨i, j⟩)
    · rcases u₁ with (_ | _) | (i₁ | _) <;> cases h₁
      rcases u₂ with (_ | _) | (i₂ | _) <;> cases h₂
      exact hne (by rw [hmono.injective heq])
    · rcases u₁ with (_ | _) | (_ | ij₁) <;> cases h₁
      rcases u₂ with (_ | _) | (_ | ij₂) <;> cases h₂
      exact hne (by rw [hfdc_inj heq])
    · rcases u₁ with (_ | _) | (_ | ⟨i₁, j₁⟩)
      swap
      · exact h₁.elim
      swap
      · exact h₁.elim
      · rcases u₂ with (_ | _) | (_ | ⟨i₂, j₂⟩)
        swap
        · exact h₂.elim
        swap
        · exact h₂.elim
        · exact hne rfl
        · exact (hbinj i).2.1 j₂ heq.symm
      · rcases h₁ with rfl
        rcases u₂ with (_ | _) | (_ | ⟨i₂, j₂⟩)
        swap
        · exact h₂.elim
        swap
        · exact h₂.elim
        · exact (hbinj i).2.1 j₁ heq
        · rcases h₂ with rfl; exact hne (by rw [(hbinj i).1 heq])
    · rcases u₁ with (_ | _) | (i₁ | _)
      · exact h₁.elim
      · rcases u₂ with (_ | _) | (i₂ | _)
        · exact h₂.elim
        · exact hne rfl
        · rcases h₂ with rfl; exact (hbinj i₂).2.2 j heq.symm
        · exact h₂.elim
      · rcases h₁ with rfl; rcases u₂ with (_ | _) | (i₂ | _)
        · exact h₂.elim
        · exact (hbinj i₁).2.2 j heq
        · rcases h₂ with rfl; exact hne rfl
        · exact h₂.elim
      · exact h₁.elim
  have hSd : incidentColorFinset G f (Sum.inl true) = Finset.Icc 1 ((p : ℤ) * q) := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · rcases (h_40 G f _ z).1 hz with ⟨x, hx, rfl⟩
      rcases x with (_ | _) | (_ | ⟨i, j⟩)
      · exact hx.elim
      · exact hx.elim
      · exact hx.elim
      rw [hf_eq (Sum.inl true) (Sum.inr (Sum.inr (i, j))) trivial]; dsimp [c, fdc]
      have hi : (i.1 : ℤ) + 1 ≤ p := by exact_mod_cast i.2
      have hj : (j.1 : ℤ) + 1 ≤ q := by exact_mod_cast j.2
      have hhi := mul_le_mul_of_nonneg_right (show (i.1 : ℤ) ≤ (p : ℤ) - 1 by omega)
        (Int.natCast_nonneg q)
      have h00 : (0 : ℤ) ≤ (i.1 : ℤ) * q := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      exact mem_Icc.2 ⟨by omega, by rw [sub_mul, one_mul] at hhi; omega⟩
    · rw [card_icf G hprop, hd_true, Int.card_Icc]
      have _ : (1 : ℤ) ≤ (p : ℤ) * q := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
      have hcast : (((p : ℤ) * q).toNat) = p * q := by
        rw [← Nat.cast_mul]; exact Int.toNat_natCast _
      omega
  have hSa : incidentColorFinset G f (Sum.inl false) = univ.image fab := by
    ext z; simp only [h_40, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨x, hx, hz⟩ => ?_, fun ⟨i, hi⟩ => ⟨Sum.inr (Sum.inl i), trivial,
      (hf_eq (Sum.inl false) (Sum.inr (Sum.inl i)) trivial).trans hi⟩⟩
    rcases x with (_ | _) | (i | _)
    · exact hx.elim
    · exact hx.elim
    · exact ⟨i, (hf_eq (Sum.inl false) (Sum.inr (Sum.inl i)) trivial).symm.trans hz⟩
    · exact hx.elim
  have hSb : ∀ i : Fin p, incidentColorFinset G f (Sum.inr (Sum.inl i)) =
      insert (fab i) (univ.image (fbc i)) := fun i => by
    ext z; simp only [h_40, mem_insert, mem_image, mem_univ, true_and]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with (_ | _) | (_ | ⟨i', j⟩)
      · exact Or.inl (hf_eq _ _ trivial)
      · exact hx.elim
      · exact hx.elim
      · rcases hx with rfl
        exact Or.inr ⟨j, (hf_eq (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (i, j))) rfl).symm⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Sum.inl false, trivial, hf_eq _ _ trivial⟩
      · exact ⟨Sum.inr (Sum.inr (i, j)), rfl, hf_eq _ _ (show G.Adj _ _ from rfl)⟩
  have hSc : ∀ i : Fin p, ∀ j : Fin q,
      incidentColorFinset G f (Sum.inr (Sum.inr (i, j))) = {fbc i j, fdc i j} := fun i j => by
    ext z; simp only [h_40, mem_insert, mem_singleton]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with (_ | _) | (i' | _)
      · exact hx.elim
      · exact Or.inr (hf_eq _ _ trivial)
      · rcases hx with rfl; exact Or.inl (hf_eq _ _ rfl)
      · exact hx.elim
    · rintro (rfl | rfl)
      · exact ⟨Sum.inr (Sum.inl i), rfl, hf_eq _ _ (show G.Adj _ _ from rfl)⟩
      · exact ⟨Sum.inl true, trivial, hf_eq _ _ trivial⟩
  refine ⟨f, hprop, ?_, ?_, hSb, fun i j => ?_⟩
  · rw [hSd]; exact fld_Icc 1 ((p : ℤ) * q) (by exact_mod_cast Nat.mul_pos (by omega) (by omega))
  · have hne : (univ.image fab).Nonempty :=
      ⟨fab ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
    have hmin : (univ.image fab).min' hne = fab ⟨0, by omega⟩ := le_antisymm
      (Finset.min'_le _ _ (mem_image_of_mem _ (mem_univ _)))
      (by rcases mem_image.1 (Finset.min'_mem _ hne) with ⟨i, _, hi⟩
          rw [← hi]; exact hmono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _)))
    have hmax : (univ.image fab).max' hne = fab ⟨p - 1, by omega⟩ := le_antisymm
      (by rcases mem_image.1 (Finset.max'_mem _ hne) with ⟨i, _, hi⟩
          rw [← hi]; exact hmono.monotone (Fin.mk_le_mk.2 (by omega)))
      (Finset.le_max' _ _ (mem_image_of_mem _ (mem_univ _)))
    rw [hSa]; simp [finsetLocalDef, hne, hmin, hmax, card_image_of_injective _ hmono.injective]
  · rw [hSc i j]; rcases lt_or_gt_of_ne ((hbinj i).2.2 j) with hlt | hgt
    · rw [h_19 _ _ hlt, abs_of_neg (by omega)]; omega
    · rw [Finset.pair_comm, h_19 _ _ hgt, abs_of_pos (by omega)]

open Finset in
private lemma h_81 {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hgt : p + 2 * q + 2 < p * q)
    [DecidableRel (hertzGraph p q).Adj]
    (hdt : (hertzGraph p q).degree (Sum.inl true) = p * q)
    (hdb : ∀ i : Fin p, (hertzGraph p q).degree (Sum.inr (Sum.inl i)) = q + 1) :
    deficiency (hertzGraph p q) ≤ p * q - p - 2 * q - 2 := by
  let G := hertzGraph p q
  let D := p * q - p - 2 * q - 2
  let fab : Fin p → ℤ := fun i =>
    if i.1 = 0 then (q : ℤ) + 2
    else if i.1 + 1 = p then ((p - 1 : ℕ) : ℤ) * q - 1
    else if i.1 + 2 = p then ((i.1 + 1 : ℕ) : ℤ) * q - 2
    else (i.1 : ℤ) * q + 3
  let fbc : Fin p → Fin q → ℤ := fun i j =>
    if i.1 = 0 then 2 + j.1
    else if i.1 + 1 = p then ((p - 1 : ℕ) : ℤ) * q + j.1
    else if i.1 + 2 = p then
      if j.1 + 2 < q then (i.1 : ℤ) * q + j.1
      else if j.1 + 2 = q then ((i.1 + 1 : ℕ) : ℤ) * q
      else ((i.1 + 1 : ℕ) : ℤ) * q - 1
    else
      if j.1 = 0 then (i.1 : ℤ) * q + 2
      else if j.1 = 1 then (i.1 : ℤ) * q + 1
      else (i.1 : ℤ) * q + 2 + j.1
  have hq4 : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hmono : StrictMono fab := fun i₁ i₂ hlt => by
    have h12 : (i₁.1 : ℤ) + 1 ≤ i₂.1 := by exact_mod_cast (Fin.lt_def.1 hlt)
    have _ : i₁.1 < p := i₁.2; have _ : i₂.1 < p := i₂.2
    have hmul : (i₁.1 : ℤ) * q + q ≤ (i₂.1 : ℤ) * q := by
      simpa only [add_mul, one_mul] using
        Int.mul_le_mul_of_nonneg_right h12 (by omega : (0 : ℤ) ≤ q)
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hq1 : (q : ℤ) ≤ (i₂.1 : ℤ) * q := by
      simpa only [one_mul] using
        Int.mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ i₂.1) (by omega : (0 : ℤ) ≤ q)
    have h2m : 2 ≤ i₂.1 → 2 * (q : ℤ) ≤ (i₂.1 : ℤ) * q := fun _ =>
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2d : i₁.1 + 2 ≤ i₂.1 → (i₁.1 : ℤ) * q + 2 * q ≤ (i₂.1 : ℤ) * q := fun _ => by
      simpa only [add_mul] using Int.mul_le_mul_of_nonneg_right
        (by omega : (i₁.1 : ℤ) + 2 ≤ i₂.1) (by omega : (0 : ℤ) ≤ q)
    dsimp only [fab]; split_ifs <;> push_cast [hp1, add_mul, one_mul]
    all_goals (
      have _ : i₂.1 + 1 = p → ((p : ℤ) - 1) * q = (i₂.1 : ℤ) * q := fun _ =>
        congrArg (· * (q : ℤ)) (by omega)
      omega)
  have hok : ∀ i : Fin p, Function.Injective (fbc i) ∧ (∀ j : Fin q, fbc i j ≠ fab i) ∧
      ∀ j : Fin q, fbc i j ≠ (i.1 : ℤ) * q + 1 + j.1 := fun i => by
    refine ⟨fun j₁ j₂ he => Fin.ext ?_, fun j => ?_, fun j => ?_⟩
    · have _ := j₁.2; have _ := j₂.2; dsimp only [fbc] at he; by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceIte] at he; omega
      · rw [if_neg h0] at he; by_cases h1 : i.1 + 1 = p
        · simp only [h1, ↓reduceIte] at he; omega
        · rw [if_neg h1] at he; by_cases h2 : i.1 + 2 = p
          · rw [if_pos h2] at he; split_ifs at he <;> push_cast [add_mul, one_mul] at he <;> omega
          · rw [if_neg h2] at he; split_ifs at he <;> omega
    · have _ := j.2; dsimp only [fbc, fab]; by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceIte]; omega
      · rw [if_neg h0, if_neg h0]; by_cases h1 : i.1 + 1 = p
        · simp only [h1, ↓reduceIte]; omega
        · rw [if_neg h1, if_neg h1]; by_cases h2 : i.1 + 2 = p
          · rw [if_pos h2, if_pos h2]; split_ifs <;> push_cast [add_mul, one_mul] <;> omega
          · rw [if_neg h2, if_neg h2]; split_ifs <;> omega
    · have _ := j.2; have _ := i.2; dsimp only [fbc]; by_cases h0 : i.1 = 0
      · rw [if_pos h0]; simp only [h0, Nat.cast_zero, zero_mul, zero_add]; omega
      · rw [if_neg h0]; by_cases h1 : i.1 + 1 = p
        · rw [if_pos h1, show p - 1 = i.1 by omega]; omega
        · rw [if_neg h1]; split_ifs <;> push_cast [add_mul, one_mul] <;> omega
  rcases hz_build hp hq hdt fab fbc hmono hok with ⟨f, hf, hd0, haD, hSb, hSc⟩
  have hb0 : ∀ i : Fin p, finsetLocalDef (incidentColorFinset G f (Sum.inr (Sum.inl i))) = 0 :=
    fun i => by
      let lo : ℤ := if i.1 = 0 then 2
        else if i.1 + 1 = p then ((p - 1 : ℕ) : ℤ) * q - 1
        else if i.1 + 2 = p then (i.1 : ℤ) * q
        else (i.1 : ℤ) * q + 1
      have heq : incidentColorFinset G f (Sum.inr (Sum.inl i)) = Finset.Icc lo (lo + q) := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · rw [hSb i] at hz; rcases mem_insert.1 hz with rfl | hz'
          · refine mem_Icc.2 (by
              have _ := i.2; have _ : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
              dsimp only [fab, lo]; split_ifs <;> push_cast [add_mul, one_mul] <;> omega)
          · rcases mem_image.1 hz' with ⟨j, _, rfl⟩; refine mem_Icc.2 (by
              have _ := j.2; have _ := i.2; have _ : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
              dsimp only [fbc, lo]; split_ifs <;> push_cast [add_mul, one_mul] <;> omega)
        · rw [card_icf G hf, hdb i, Int.card_Icc]; omega
      rw [heq]; exact fld_Icc lo (lo + q) (by omega)
  have hc0 : ∀ ij : Fin p × Fin q,
      finsetLocalDef (incidentColorFinset G f (Sum.inr (Sum.inr ij))) = 0 := fun ⟨i, j⟩ => by
    rw [hSc i j]; have hle1 : |fbc i j - ((i.1 : ℤ) * q + 1 + j.1)| ≤ 1 := by
      rw [abs_le]; have _ := j.2; have _ := i.2
      have _ : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      dsimp only [fbc]; by_cases h0 : i.1 = 0
      · rw [if_pos h0]; simp only [h0, Nat.cast_zero, zero_mul, zero_add]; omega
      · rw [if_neg h0]; by_cases h1 : i.1 + 1 = p
        · rw [if_pos h1, show (i.1 : ℤ) = (p - 1 : ℕ) by omega]; omega
        · rw [if_neg h1]; split_ifs <;> push_cast [add_mul, one_mul] <;> omega
    omega
  refine h_46 G hf (le_of_eq ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_sum_type, hd0, haD,
    sum_eq_zero (fun i _ => hb0 i), sum_eq_zero (fun ij _ => hc0 ij)]
  have hf0 : fab ⟨0, by omega⟩ = (q : ℤ) + 2 := by simp [fab]
  have hfp : fab ⟨p - 1, by omega⟩ = ((p - 1 : ℕ) : ℤ) * q - 1 := by
    dsimp [fab]; rw [if_neg (by omega), if_pos (by omega)]
  rw [hf0, hfp]; have hsub : ((p - 1 : ℕ) : ℤ) * q - 1 - ((q : ℤ) + 2) + 1 = (D : ℤ) + p := by
    have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have h2 : (D : ℤ) = (p : ℤ) * q - p - 2 * q - 2 := by
      dsimp [D]; omega
    rw [h1, h2]; ring
  rw [hsub]; omega

open Finset in
private lemma h_80 {p q : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hgt : p + 2 * q + 2 < p * q)
    [DecidableRel (hertzGraph p q).Adj]
    (hdt : (hertzGraph p q).degree (Sum.inl true) = p * q) :
    localDef (hertzGraph p q) ≤ (p * q - p - 2 * q - 2 + 4) / 5 := by
  let G := hertzGraph p q
  let D := p * q - p - 2 * q - 2
  let d1 := (D + 4) / 5; let d2 := (D + 3) / 5; let d3 := (D + 2) / 5; let d4 := (D + 1) / 5
  let d5 := D / 5; have hDsum : d1 + d2 + d3 + d4 + d5 = D := by omega
  have hk1 : 1 ≤ d1 := by omega
  let a0 : ℤ := (q : ℤ) + 2 + d1 + d2; let ap : ℤ := ((p - 1 : ℕ) : ℤ) * q - 1 - d4 - d5
  have hap_sub : ap - a0 + 1 = (p : ℤ) + d3 := by
    have h1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have h2 : (D : ℤ) = (p : ℤ) * q - p - 2 * q - 2 := by dsimp [D]; omega
    have h3 : (d1 : ℤ) + d2 + d3 + d4 + d5 = D := by exact_mod_cast hDsum
    dsimp only [a0, ap]; rw [h1]; linarith
  let fab : Fin p → ℤ := fun i =>
    if i.1 = 0 then a0
    else if i.1 + 1 = p then ap
    else max (a0 + i.1) (min (ap - ((p - 1 - i.1 : ℕ) : ℤ))
      (if i.1 + 2 = p then ((i.1 + 1 : ℕ) : ℤ) * q - 2 else (i.1 : ℤ) * q + 3))
  let fbc : Fin p → Fin q → ℤ := fun i j =>
    if i.1 = 0 then 2 + (d1 : ℤ) + j.1
    else if i.1 + 1 = p then ((p - 1 : ℕ) : ℤ) * q - d5 + j.1
    else
      let a := fab i
      if ((i.1 + 1 : ℕ) : ℤ) * q + 1 < a then
        let s1 := min (d1 : ℤ) (a - (((i.1 + 1 : ℕ) : ℤ) * q + 2))
        (i.1 : ℤ) * q + 2 + s1 + j.1
      else if a < (i.1 : ℤ) * q then
        let s1 := min (d1 : ℤ) ((i.1 : ℤ) * q - 1 - a)
        (i.1 : ℤ) * q - s1 + j.1
      else if (i.1 : ℤ) * q + 2 ≤ a then
        let c0 := (i.1 : ℤ) * q + 2 + j.1
        if c0 < a then c0 else c0 + 1
      else
        let c0 := (i.1 : ℤ) * q + j.1
        if c0 ≤ a then c0 - 1 else c0
  have hq4 : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hlohi : ∀ i : Fin p, a0 + i.1 ≤ ap - ((p - 1 - i.1 : ℕ) : ℤ) := fun i => by
    have : ((p - 1 - i.1 : ℕ) : ℤ) = (p : ℤ) - 1 - i.1 := by have := i.2; omega
    omega
  have hmono : StrictMono fab := fun i₁ i₂ hlt => by
    have h12 : (i₁.1 : ℤ) + 1 ≤ i₂.1 := by exact_mod_cast (Fin.lt_def.1 hlt)
    have lh1 := hlohi i₁; have lh2 := hlohi i₂
    have hp1 : ((p - 1 - i₁.1 : ℕ) : ℤ) = (p : ℤ) - 1 - i₁.1 := by have := i₁.2; omega
    have hp2 : ((p - 1 - i₂.1 : ℕ) : ℤ) = (p : ℤ) - 1 - i₂.1 := by have := i₂.2; omega
    by_cases h10 : i₁.1 = 0
    · have hf1 : fab i₁ = a0 := if_pos h10
      rw [hf1]; dsimp only [fab]; rw [if_neg (by omega)]; by_cases h2p : i₂.1 + 1 = p
      · rw [if_pos h2p]; have := i₂.2; omega
      · rw [if_neg h2p]; exact lt_of_lt_of_le (by omega) (le_max_left ..)
    · by_cases h2p : i₂.1 + 1 = p
      · have hf2 : fab i₂ = ap := by dsimp only [fab]; rw [if_neg (by omega), if_pos h2p]
        have hf1 : fab i₁ ≤ ap - ((p - 1 - i₁.1 : ℕ) : ℤ) := by
          dsimp only [fab]; rw [if_neg h10, if_neg (by omega)]; exact max_le lh1 (min_le_left ..)
        omega
      · let md : Fin p → ℤ := fun k =>
          if k.1 + 2 = p then ((k.1 + 1 : ℕ) : ℤ) * q - 2 else (k.1 : ℤ) * q + 3
        have hmid : md i₁ < md i₂ := by
          have _ := i₁.2; have _ := i₂.2; have hmul : (i₁.1 : ℤ) * q + q ≤ (i₂.1 : ℤ) * q := by
            have := mul_le_mul_of_nonneg_right h12 (by omega : (0 : ℤ) ≤ q)
            rwa [add_mul, one_mul] at this
          dsimp only [md]; split_ifs <;> push_cast [add_mul, one_mul] <;> omega
        change (if _ then _ else if _ then _ else max (a0 + i₁.1) (min _ (md i₁))) <
          (if _ then _ else if _ then _ else max (a0 + i₂.1) (min _ (md i₂)))
        rw [if_neg h10, if_neg (by omega), if_neg (by omega), if_neg h2p]
        rcases le_total (a0 + i₁.1) (min (ap - ((p - 1 - i₁.1 : ℕ) : ℤ)) (md i₁)) with hA | hA
        · rw [max_eq_right hA]
          exact lt_of_lt_of_le (lt_min (lt_of_le_of_lt (min_le_left ..) (by omega))
            (lt_of_le_of_lt (min_le_right ..) hmid)) (le_max_right ..)
        · rw [max_eq_left hA]; exact lt_of_lt_of_le (by omega) (le_max_left ..)
  have hE_up : ∀ i : Fin p, i.1 ≠ 0 → i.1 + 1 ≠ p → ((i.1 + 1 : ℕ) : ℤ) * q + 1 < fab i →
      fab i - (((i.1 + 1 : ℕ) : ℤ) * q + 2) ≤ 2 * (d1 : ℤ) := by
    intro i hi0 hip hgt
    have hmid_le : (if i.1 + 2 = p then ((i.1 + 1 : ℕ) : ℤ) * q - 2 else (i.1 : ℤ) * q + 3) ≤
        ((i.1 + 1 : ℕ) : ℤ) * q + 1 := by
      split_ifs <;> push_cast [add_mul, one_mul] <;> omega
    have hfa : fab i = a0 + i.1 := by
      dsimp only [fab] at hgt ⊢; rw [if_neg hi0, if_neg hip] at hgt ⊢; exact max_eq_left (by
        have hm : min (ap - ((p - 1 - i.1 : ℕ) : ℤ))
            (if i.1 + 2 = p then ((i.1 + 1 : ℕ) : ℤ) * q - 2 else (i.1 : ℤ) * q + 3) ≤
            ((i.1 + 1 : ℕ) : ℤ) * q + 1 := (min_le_right ..).trans hmid_le
        by_contra hle; exact not_le.2 hgt (max_le ((le_of_not_ge hle).trans hm) hm))
    have hmul : (q : ℤ) + i.1 ≤ ((i.1 + 1 : ℕ) : ℤ) * q := by
      have h1 : (i.1 : ℤ) ≤ (i.1 : ℤ) * (q - 1) :=
        le_mul_of_one_le_right (by omega) (by omega)
      push_cast [add_mul, one_mul]; linarith
    rw [hfa]; dsimp only [a0]; omega
  have hE_dn : ∀ i : Fin p, i.1 ≠ 0 → i.1 + 1 ≠ p → fab i < (i.1 : ℤ) * q →
      (i.1 : ℤ) * q - 1 - fab i ≤ 2 * (d1 : ℤ) := by
    intro i hi0 hip hlt
    have hmid_ge : (i.1 : ℤ) * q ≤
        (if i.1 + 2 = p then ((i.1 + 1 : ℕ) : ℤ) * q - 2 else (i.1 : ℤ) * q + 3) := by
      split_ifs <;> push_cast [add_mul, one_mul] <;> omega
    have hfa : fab i = ap - ((p - 1 - i.1 : ℕ) : ℤ) := by
      dsimp only [fab] at hlt ⊢; rw [if_neg hi0, if_neg hip] at hlt ⊢
      have hlt2 : ap - ((p - 1 - i.1 : ℕ) : ℤ) < (i.1 : ℤ) * q := by
        by_contra hge
        exact not_le.2 hlt ((le_min (le_of_not_gt hge) hmid_ge).trans (le_max_right ..))
      rw [min_eq_left (hlt2.le.trans hmid_ge), max_eq_right (hlohi i)]
    have hk : (1 : ℤ) ≤ (p - 1 - i.1 : ℕ) := by have := i.2; omega
    have hmul : ((i.1 : ℤ) - ((p - 1 : ℕ) : ℤ)) * q + ((p - 1 - i.1 : ℕ) : ℤ) ≤ 0 := by
      have h1 : ((p - 1 - i.1 : ℕ) : ℤ) * 1 ≤ ((p - 1 - i.1 : ℕ) : ℤ) * q :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have he : (i.1 : ℤ) - ((p - 1 : ℕ) : ℤ) = -((p - 1 - i.1 : ℕ) : ℤ) := by
        have := i.2; omega
      rw [he]; linarith
    rw [hfa]; dsimp only [ap]
    have : (i.1 : ℤ) * q - ((p - 1 : ℕ) : ℤ) * q = ((i.1 : ℤ) - ((p - 1 : ℕ) : ℤ)) * q := by
      ring
    omega
  have hok : ∀ i : Fin p, Function.Injective (fbc i) ∧ (∀ j : Fin q, fbc i j ≠ fab i) ∧
      ∀ j : Fin q, fbc i j ≠ (i.1 : ℤ) * q + 1 + j.1 := fun i => by
    refine ⟨fun j₁ j₂ he => Fin.ext ?_, fun j => ?_, fun j => ?_⟩
    · dsimp [fbc] at he; split_ifs at he <;> omega
    · have hj : (j.1 : ℤ) < q := by exact_mod_cast j.2
      dsimp [fbc, a0, ap]; by_cases h0 : i.1 = 0
      · simp [h0, fab, a0]; omega
      · by_cases hp' : i.1 + 1 = p
        · simp [h0, hp', fab, ap]; omega
        · simp only [if_neg h0, if_neg hp']; by_cases c1 : ((i.1 : ℤ) + 1) * q + 1 < fab i
          · rw [if_pos c1]; rw [add_mul, one_mul] at c1 ⊢
            rcases le_total (d1 : ℤ) (fab i - ((i.1 : ℤ) * q + q + 2)) with hm | hm <;>
              [rw [min_eq_left hm]; rw [min_eq_right hm]] <;> omega
          · rw [if_neg c1]; by_cases c2 : fab i < (i.1 : ℤ) * q
            · rw [if_pos c2]
              rcases le_total (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i) with hm | hm <;>
                [rw [min_eq_left hm]; rw [min_eq_right hm]] <;> omega
            · rw [if_neg c2]; split_ifs <;> omega
    · have hi := i.2; dsimp [fbc]; by_cases h0 : i.1 = 0
      · simp [h0]; omega
      · by_cases hp' : i.1 + 1 = p
        · simp only [if_neg h0, if_pos hp']; rw [show ((p - 1 : ℕ) : ℤ) = i.1 by omega]; omega
        · simp only [if_neg h0, if_neg hp']; by_cases c1 : ((i.1 : ℤ) + 1) * q + 1 < fab i
          · rw [if_pos c1]
            have : 0 ≤ min (d1 : ℤ) (fab i - (((i.1 : ℤ) + 1) * q + 2)) :=
              le_min (by omega) (by omega)
            omega
          · rw [if_neg c1]; by_cases c2 : fab i < (i.1 : ℤ) * q
            · rw [if_pos c2]
              have : 0 ≤ min (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i) :=
                le_min (by omega) (by omega)
              omega
            · rw [if_neg c2]; split_ifs <;> omega
  rcases hz_build hp hq hdt fab fbc hmono hok with ⟨f, hf, hd0, haD, hSb, hSc⟩
  refine h_43 G hf fun x => ?_
  rcases x with (_ | _) | (i | ⟨i, j⟩)
  · rw [haD]; have hf0 : fab ⟨0, by omega⟩ = a0 := rfl; have hfp : fab ⟨p - 1, by omega⟩ = ap := by
      dsimp [fab]; rw [if_neg (by omega), if_pos (by omega)]
    rw [hf0, hfp, hap_sub]; omega
  · rw [hd0]; omega
  · have hint_sing : ∀ (lo : ℤ) (a : ℤ), (univ.image (fbc i) = Finset.Icc lo (lo + q - 1)) →
        (lo + q - 1 < a ∧ a - (lo + q) ≤ d1 ∨ a < lo ∧ lo - 1 - a ≤ d1) →
        finsetLocalDef (insert a (univ.image (fbc i))) ≤ d1 := by
      intro lo a himg hside; have hq1 : (1 : ℤ) ≤ q := by omega
      rw [himg]; rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : insert a (Finset.Icc lo (lo + q - 1)) =
            Finset.Icc lo (lo + q - 1) ∪ Finset.Icc a a := by
          ext z; simp
        rw [heq, h_58 _ _ _ _ (by omega) h1 le_rfl]; omega
      · have heq : insert a (Finset.Icc lo (lo + q - 1)) =
            Finset.Icc a a ∪ Finset.Icc lo (lo + q - 1) := by
          ext z; simp [Finset.Icc_self]
        rw [heq, h_58 _ _ _ _ le_rfl h1 (by omega)]; omega
    have himg_shift : ∀ (lo : ℤ), (∀ j : Fin q, fbc i j = lo + j.1) →
        univ.image (fbc i) = Finset.Icc lo (lo + q - 1) := fun lo hfn => by
      refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · rcases mem_image.1 hz with ⟨j, _, rfl⟩
        rw [hfn j]; have : (j.1 : ℤ) < q := by exact_mod_cast j.2
        exact mem_Icc.2 ⟨by omega, by omega⟩
      · rw [card_image_of_injective _ (hok i).1, card_fin, Int.card_Icc]; omega
    rw [hSb i]; by_cases h0 : i.1 = 0
    · have hfa : fab i = a0 := if_pos h0
      rw [hfa]; exact hint_sing (2 + d1) a0 (himg_shift _ fun j => by simp [fbc, h0])
        (Or.inl ⟨by dsimp [a0]; omega, by dsimp [a0]; omega⟩)
    · by_cases hp' : i.1 + 1 = p
      · have hfa : fab i = ap := by dsimp [fab]; rw [if_neg h0, if_pos hp']
        rw [hfa]; exact hint_sing (((p - 1 : ℕ) : ℤ) * q - d5) ap
          (himg_shift _ fun j => by simp [fbc, h0, hp'])
          (Or.inr ⟨by dsimp [ap]; omega, by dsimp [ap]; omega⟩)
      · by_cases c1 : ((i.1 + 1 : ℕ) : ℤ) * q + 1 < fab i
        · let s1 := min (d1 : ℤ) (fab i - (((i.1 + 1 : ℕ) : ℤ) * q + 2))
          have hE := hE_up i h0 hp' c1; refine hint_sing ((i.1 : ℤ) * q + 2 + s1) (fab i)
            (himg_shift _ fun j => by
              dsimp only [fbc, s1]; rw [if_neg h0, if_neg hp', if_pos c1]) (Or.inl ⟨?_, ?_⟩)
          · dsimp only [s1]; push_cast [add_mul, one_mul] at c1 ⊢
            rcases le_total (d1 : ℤ) (fab i - ((i.1 : ℤ) * q + q + 2)) with hm | hm <;>
              [rw [min_eq_left hm]; rw [min_eq_right hm]] <;> omega
          · dsimp only [s1]; push_cast [add_mul, one_mul] at hE c1 ⊢
            rcases le_total (d1 : ℤ) (fab i - ((i.1 : ℤ) * q + q + 2)) with hm | hm <;>
              [rw [min_eq_left hm]; rw [min_eq_right hm]] <;> omega
        · by_cases c2 : fab i < (i.1 : ℤ) * q
          · let s1 := min (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i)
            have hE := hE_dn i h0 hp' c2; refine hint_sing ((i.1 : ℤ) * q - s1) (fab i)
              (himg_shift _ fun j => by
                dsimp only [fbc, s1]; rw [if_neg h0, if_neg hp', if_neg c1, if_pos c2])
              (Or.inr ⟨?_, ?_⟩)
            · dsimp [s1]
              rcases le_total (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i) with hm | hm <;>
                [rw [min_eq_left hm]; rw [min_eq_right hm]] <;> omega
            · dsimp [s1]
              rcases le_total (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i) with hm | hm <;>
                [rw [min_eq_left hm]; rw [min_eq_right hm]] <;> omega
          · by_cases c3 : (i.1 : ℤ) * q + 2 ≤ fab i
            · have heq : insert (fab i) (univ.image (fbc i)) =
                  Finset.Icc ((i.1 : ℤ) * q + 2) ((i.1 : ℤ) * q + 2 + q) := by
                refine Finset.eq_of_subset_of_card_le (fun z hz => mem_Icc.2 ?_) ?_
                · have c1' : fab i ≤ (i.1 : ℤ) * q + q + 1 := by
                    push_cast [add_mul, one_mul] at c1; omega
                  rcases mem_insert.1 hz with rfl | hz'
                  · omega
                  · rcases mem_image.1 hz' with ⟨j, _, rfl⟩
                    have : (j.1 : ℤ) < q := by exact_mod_cast j.2
                    dsimp only [fbc]; rw [if_neg h0, if_neg hp', if_neg c1, if_neg c2, if_pos c3]
                    split_ifs <;> omega
                · rw [card_insert_of_notMem (by
                      simp only [mem_image, mem_univ, true_and, not_exists]; exact (hok i).2.1),
                    card_image_of_injective _ (hok i).1, card_fin, Int.card_Icc]
                  omega
              rw [heq, fld_Icc _ _ (by omega)]; omega
            · have heq : insert (fab i) (univ.image (fbc i)) =
                  Finset.Icc ((i.1 : ℤ) * q - 1) ((i.1 : ℤ) * q - 1 + q) := by
                refine Finset.eq_of_subset_of_card_le (fun z hz => mem_Icc.2 ?_) ?_
                · rcases mem_insert.1 hz with rfl | hz'
                  · omega
                  · rcases mem_image.1 hz' with ⟨j, _, rfl⟩
                    have : (j.1 : ℤ) < q := by exact_mod_cast j.2
                    dsimp only [fbc]; rw [if_neg h0, if_neg hp', if_neg c1, if_neg c2, if_neg c3]
                    split_ifs <;> omega
                · rw [card_insert_of_notMem (by
                      simp only [mem_image, mem_univ, true_and, not_exists]; exact (hok i).2.1),
                    card_image_of_injective _ (hok i).1, card_fin, Int.card_Icc]
                  omega
              rw [heq, fld_Icc _ _ (by omega)]; omega
  · rw [hSc i j]; have habs : |fbc i j - ((i.1 : ℤ) * q + 1 + j.1)| ≤ (d1 : ℤ) + 1 := by
      rw [abs_le]; dsimp [fbc]; by_cases h0 : i.1 = 0
      · simp [h0]; omega
      · by_cases hp' : i.1 + 1 = p
        · simp only [if_neg h0, if_pos hp']; rw [show ((p - 1 : ℕ) : ℤ) = i.1 by omega]; omega
        · simp only [if_neg h0, if_neg hp']; by_cases c1 : ((i.1 : ℤ) + 1) * q + 1 < fab i
          · rw [if_pos c1]
            have hlo : 0 ≤ min (d1 : ℤ) (fab i - (((i.1 : ℤ) + 1) * q + 2)) :=
              le_min (by omega) (by omega)
            have hhi : min (d1 : ℤ) (fab i - (((i.1 : ℤ) + 1) * q + 2)) ≤ d1 := min_le_left ..
            omega
          · rw [if_neg c1]; by_cases c2 : fab i < (i.1 : ℤ) * q
            · rw [if_pos c2]
              have hlo : 0 ≤ min (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i) :=
                le_min (by omega) (by omega)
              have hhi : min (d1 : ℤ) ((i.1 : ℤ) * q - 1 - fab i) ≤ d1 := min_le_left ..; omega
            · rw [if_neg c2]; split_ifs <;> omega
    have _ := abs_nonneg (fbc i j - ((i.1 : ℤ) * q + 1 + j.1)); omega

open Finset in
open SimpleGraph in
/-- **Exact deficiency and exact local deficiency of Hertz's bipartite graphs `H_{p, q}`**: for all
`p >= 4` and `q >= 4` with `p + 2 * q + 2 < p * q`, setting `D = p * q - p - 2 * q - 2 >= 1`,
`hertzGraph p q` is connected, simple, and bipartite with `def(H_{p, q}) = D` and
`def_loc(H_{p, q}) = (D + 4) / 5` (`= ceil(D / 5)`). -/
theorem hertz_exact_deficiency_and_localDef (p q : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (hD : p + 2 * q + 2 < p * q) :
    let D := p * q - p - 2 * q - 2; let G := hertzGraph p q
    G.Connected ∧ G.IsBipartite ∧ deficiency G = D ∧ localDef G = (D + 4) / 5 := by
  classical
  intro D G
  let V := Bool ⊕ Fin p ⊕ (Fin p × Fin q)
  have hDpos : 1 ≤ D := by omega
  have hconn : G.Connected := by
    have toA : ∀ x : V, G.Reachable (Sum.inl false) x := by
      rintro ((_ | _) | (i | ⟨i, j⟩))
      · exact Reachable.refl _
      · have h1 : G.Adj (Sum.inl false) (Sum.inr (Sum.inl ⟨0, by omega⟩)) := trivial
        have h2 : G.Adj (Sum.inr (Sum.inl ⟨0, by omega⟩))
            (Sum.inr (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩))) := rfl
        have h3 : G.Adj (Sum.inr (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)))
            (Sum.inl true) := trivial
        exact h1.reachable.trans (h2.reachable.trans h3.reachable)
      · exact Adj.reachable trivial
      · exact (Adj.reachable (v := Sum.inr (Sum.inl i)) trivial).trans
          (Adj.reachable rfl)
    exact Connected.mk fun x y => (toA x).symm.trans (toA y)
  have hbip : G.IsBipartite := ⟨SimpleGraph.Coloring.mk
      (fun x => match x with
        | Sum.inl false => 0
        | Sum.inl true => 1
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr _) => 0)
      (fun {x y} h => by
        rcases x with (_ | _) | (i | ij) <;> rcases y with (_ | _) | (i' | ij') <;>
          simp [G, hertzGraph] at h ⊢)⟩
  have hdeg : G.degree (Sum.inl false) = p ∧ G.degree (Sum.inl true) = p * q ∧
      (∀ i : Fin p, G.degree (Sum.inr (Sum.inl i)) = q + 1) ∧
      (∀ ij : Fin p × Fin q, G.degree (Sum.inr (Sum.inr ij)) = 2) := by
    refine ⟨?_, ?_, fun i => ?_, fun ⟨i, j⟩ => ?_⟩
    · rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inl false) =
          univ.image (fun i : Fin p => (Sum.inr (Sum.inl i) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; trivial⟩
        rcases x with (_ | _) | (v | _)
        exacts [h.elim, h.elim, mem_image_of_mem _ (mem_univ v), h.elim]
      rw [this, card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)), card_fin]
    · rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inl true) =
          univ.image (fun ij : Fin p × Fin q => (Sum.inr (Sum.inr ij) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; trivial⟩
        rcases x with (_ | _) | (_ | v)
        exacts [h.elim, h.elim, h.elim, mem_image_of_mem _ (mem_univ v)]
      rw [this, card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]
      simp
    · rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inr (Sum.inl i)) =
          insert (Sum.inl false) (univ.image fun j : Fin q =>
            (Sum.inr (Sum.inr (i, j)) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases x with (_ | _) | (_ | ⟨_, j'⟩)
          · exact mem_insert_self _ _
          · cases h
          · cases h
          · cases h; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j'))
        · rcases mem_insert.1 h with rfl | h
          · trivial
          · rcases mem_image.1 h with ⟨_, _, rfl⟩; rfl
      rw [this, card_insert_of_notMem (fun h => by
          rcases mem_image.1 h with ⟨_, _, h⟩; nomatch h), card_image_of_injective _
          (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2),
        card_fin, add_comm]
    · rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inr (Sum.inr (i, j))) = {Sum.inr (Sum.inl i), Sum.inl true} := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases x with (_ | _) | (_ | _)
          · cases h
          · exact mem_insert_of_mem (mem_singleton_self _)
          · cases h; exact mem_insert_self _ _
          · cases h
        · rcases mem_insert.1 h with rfl | h
          · rfl
          · rw [mem_singleton.1 h]; trivial
      rw [this, card_pair (by rintro ⟨⟩)]
  have hlb_any : ∀ f : Sym2 V → ℤ, IsProperEdgeColoring G f → ∃ S : Finset V, S.card ≤ 5 ∧
        D ≤ ∑ v ∈ S, finsetLocalDef (incidentColorFinset G f v) := by
    intro f hf; let Sd := incidentColorFinset G f (Sum.inl true)
    have hSdc : Sd.card = p * q := by rw [card_icf G hf, hdeg.2.1]
    have hne : Sd.Nonempty := card_pos.1 (by omega)
    rcases (h_40 G f (Sum.inl true) _).1 (Sd.min'_mem hne) with
      ⟨x₁, hx₁, hmin⟩
    rcases (h_40 G f (Sum.inl true) _).1 (Sd.max'_mem hne) with
      ⟨x₂, hx₂, hmax⟩
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ : ∃ ij, x₁ = Sum.inr (Sum.inr ij) := by
      rcases x₁ with (_ | _) | (i | ij)
      · cases hx₁
      · cases hx₁
      · cases hx₁
      · exact ⟨ij, rfl⟩
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ : ∃ ij, x₂ = Sum.inr (Sum.inr ij) := by
      rcases x₂ with (_ | _) | (i | ij)
      · cases hx₂
      · cases hx₂
      · cases hx₂
      · exact ⟨ij, rfl⟩
    have hgap : (p * q : ℤ) - 1 ≤ f s(Sum.inl true, Sum.inr (Sum.inr (i₂, j₂))) -
        f s(Sum.inl true, Sum.inr (Sum.inr (i₁, j₁))) := by
      rw [hmin, hmax]
      have hc := card_le_card (show Sd ⊆ Finset.Icc (Sd.min' hne) (Sd.max' hne) from
        fun c hc => mem_Icc.2 ⟨Sd.min'_le c hc, Sd.le_max' c hc⟩)
      rw [Int.card_Icc, hSdc] at hc; have := Sd.min'_le _ (Sd.max'_mem hne); omega
    have hij_ne : (i₁, j₁) ≠ (i₂, j₂) := fun he => by
      rw [he] at hgap; have : 16 ≤ p * q := Nat.mul_le_mul hp hq; omega
    have hvsp : ∀ v u w, G.Adj v u → G.Adj v w → f s(v, w) - f s(v, u) ≤
          (G.degree v : ℤ) + (finsetLocalDef (incidentColorFinset G f v) : ℤ) - 1 := by
      intro v u w hu hw; let A := incidentColorFinset G f v
      have huA := (h_40 G f v _).2 ⟨u, hu, rfl⟩; have hwA := (h_40 G f v _).2 ⟨w, hw, rfl⟩
      have hneA : A.Nonempty := ⟨_, huA⟩
      have hge : A.max' hneA - A.min' hneA + 1 - A.card ≤ (finsetLocalDef A : ℤ) := by
        rw [finsetLocalDef, dif_pos hneA]; omega
      have _ := A.min'_le _ huA; have _ := A.le_max' _ hwA; rw [card_icf G hf v] at hge; linarith
    by_cases hi : i₁ = i₂
    · subst hi
      let S : Finset V :=
        {Sum.inr (Sum.inr (i₁, j₁)), Sum.inr (Sum.inl i₁), Sum.inr (Sum.inr (i₁, j₂))}
      have hs1 := hvsp (Sum.inr (Sum.inr (i₁, j₁))) (Sum.inl true) (Sum.inr (Sum.inl i₁))
        trivial rfl
      have hs2 := hvsp (Sum.inr (Sum.inl i₁)) (Sum.inr (Sum.inr (i₁, j₁)))
        (Sum.inr (Sum.inr (i₁, j₂))) rfl rfl
      have hs3 := hvsp (Sum.inr (Sum.inr (i₁, j₂))) (Sum.inr (Sum.inl i₁)) (Sum.inl true)
        rfl trivial
      rw [hdeg.2.2.2] at hs1 hs3; rw [hdeg.2.2.1] at hs2
      have hj_ne : j₁ ≠ j₂ := fun hj => hij_ne (Prod.ext rfl hj); have hSc : S.card = 3 := by
        dsimp only [S]; rw [card_insert_of_notMem (by simp [V, hj_ne]), card_pair (by simp [V])]
      have hSs : ∑ v ∈ S, finsetLocalDef (incidentColorFinset G f v) =
          finsetLocalDef (incidentColorFinset G f (Sum.inr (Sum.inr (i₁, j₁)))) +
          finsetLocalDef (incidentColorFinset G f (Sum.inr (Sum.inl i₁))) +
          finsetLocalDef (incidentColorFinset G f (Sum.inr (Sum.inr (i₁, j₂)))) := by
        dsimp only [S]; rw [sum_insert (by simp [V, hj_ne]), sum_pair (by simp [V]), add_assoc]
      have e1 : f s(Sum.inl true, Sum.inr (Sum.inr (i₁, j₁))) =
          f s(Sum.inr (Sum.inr (i₁, j₁)), Sum.inl true) := congrArg f Sym2.eq_swap
      have e2 : f s(Sum.inl true, Sum.inr (Sum.inr (i₁, j₂))) =
          f s(Sum.inr (Sum.inr (i₁, j₂)), Sum.inl true) := congrArg f Sym2.eq_swap
      have e3 : f s(Sum.inr (Sum.inl i₁), Sum.inr (Sum.inr (i₁, j₁))) =
          f s(Sum.inr (Sum.inr (i₁, j₁)), Sum.inr (Sum.inl i₁)) := congrArg f Sym2.eq_swap
      have e4 : f s(Sum.inr (Sum.inl i₁), Sum.inr (Sum.inr (i₁, j₂))) =
          f s(Sum.inr (Sum.inr (i₁, j₂)), Sum.inr (Sum.inl i₁)) := congrArg f Sym2.eq_swap
      exact ⟨S, by omega, by rw [hSs]; dsimp [D]; omega⟩
    · let c₁ : V := Sum.inr (Sum.inr (i₁, j₁))
      let b₁ : V := Sum.inr (Sum.inl i₁); let a₀ : V := Sum.inl false
      let b₂ : V := Sum.inr (Sum.inl i₂); let c₂ : V := Sum.inr (Sum.inr (i₂, j₂))
      let S : Finset V := {c₁, b₁, a₀, b₂, c₂}; have hs1 := hvsp c₁ (Sum.inl true) b₁ trivial rfl
      have hs2 := hvsp b₁ c₁ a₀ rfl trivial; have hs3 := hvsp a₀ b₁ b₂ trivial trivial
      have hs4 := hvsp b₂ a₀ c₂ trivial rfl; have hs5 := hvsp c₂ b₂ (Sum.inl true) rfl trivial
      rw [hdeg.2.2.2] at hs1 hs5; rw [hdeg.2.2.1] at hs2 hs4; rw [hdeg.1] at hs3
      have hSc : S.card ≤ 5 := (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (Nat.add_le_add_right
            ((card_insert_le _ _).trans (Nat.add_le_add_right
              (Finset.card_le_two) 1)) 1)) 1)
      have hSs : ∑ v ∈ S, finsetLocalDef (incidentColorFinset G f v) =
          finsetLocalDef (incidentColorFinset G f c₁) +
          (finsetLocalDef (incidentColorFinset G f b₁) +
           (finsetLocalDef (incidentColorFinset G f a₀) +
            (finsetLocalDef (incidentColorFinset G f b₂) +
             finsetLocalDef (incidentColorFinset G f c₂)))) := by
        dsimp only [S]; rw [sum_insert (by simp [V, c₁, b₁, a₀, b₂, c₂, hi]),
          sum_insert (by simp [V, b₁, a₀, b₂, c₂, hi]),
          sum_insert (by simp [V, a₀, b₂, c₂]),
          sum_pair (by simp [V, b₂, c₂])]
      have e1 : f s(Sum.inl true, c₁) = f s(c₁, Sum.inl true) := congrArg f Sym2.eq_swap
      have e2 : f s(Sum.inl true, c₂) = f s(c₂, Sum.inl true) := congrArg f Sym2.eq_swap
      have e3 : f s(b₁, c₁) = f s(c₁, b₁) := congrArg f Sym2.eq_swap
      have e4 : f s(a₀, b₁) = f s(b₁, a₀) := congrArg f Sym2.eq_swap
      have e5 : f s(b₂, a₀) = f s(a₀, b₂) := congrArg f Sym2.eq_swap
      have e6 : f s(c₂, b₂) = f s(b₂, c₂) := congrArg f Sym2.eq_swap
      refine ⟨S, hSc, ?_⟩; rw [hSs]; dsimp only [D]
      have hDz : ((p * q - p - 2 * q - 2 : ℕ) : ℤ) = (p : ℤ) * q - p - 2 * q - 2 := by omega
      dsimp only [a₀, b₁, b₂, c₁, c₂] at *; push_cast at hs1 hs2 hs3 hs4 hs5 hgap
      exact Int.ofNat_le.1 (by push_cast [hDz]; omega)
  have hdef_ge : D ≤ deficiency G := by
    rcases h_12 G with ⟨f, hf, hfd⟩; rcases hlb_any f hf with ⟨S, _, hS⟩
    exact hS.trans (hfd ▸ Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hloc_ge : (D + 4) / 5 ≤ localDef G := by
    rcases h_14 G with ⟨f, hf, hfl⟩; rcases hlb_any f hf with ⟨S, hSc, hS⟩
    have hle : ∑ v ∈ S, finsetLocalDef (incidentColorFinset G f v) ≤ 5 * localDef G := by
      calc _ ≤ ∑ _ ∈ S, localDef G := sum_le_sum fun v _ => hfl v
        _ = S.card * localDef G := by rw [sum_const, smul_eq_mul]
        _ ≤ 5 * localDef G := Nat.mul_le_mul_right _ hSc
    omega
  have hdef_le : deficiency G ≤ D := h_81 hp hq hD hdeg.2.1 hdeg.2.2.1
  have hloc_le : localDef G ≤ (D + 4) / 5 := h_80 hp hq hD hdeg.2.1
  exact ⟨hconn, hbip, le_antisymm hdef_le hdef_ge, le_antisymm hloc_le hloc_ge⟩
private lemma h_79 (m q : ℕ) (hm : 1 ≤ m) (hqm : m + 3 ≤ q) :
    let p := 2 * (m + 1); let G := hertzGraph p q
    let V := Bool ⊕ Fin p ⊕ (Fin p × Fin q); let s : ℤ := (m : ℤ) + 1
    let fab : Fin p → ℤ := fun i => s * i.1
    let fbc : Fin p → Fin q → ℤ := fun i j =>
      if m = 1 then
        if i.1 = 0 then -2 * ((j.1 : ℤ) + 1)
        else if i.1 = 1 then 2 * (if j.1 = 0 then 0 else -(j.1 : ℤ))
        else if i.1 = 2 then 2 * (if j.1 = 0 then 1 else (j.1 : ℤ) + 2)
        else 2 * (if j.1 ≤ 1 then (j.1 : ℤ) + 1 else (j.1 : ℤ) + 2)
      else if i.1 ≤ m then
        let t0 : ℤ := (m : ℤ) - q + j.1
        s * (if t0 < i.1 then t0 else t0 + 1)
      else
        let t0 : ℤ := (m : ℤ) + j.1
        s * (if t0 < i.1 then t0 else t0 + 1)
    let fdc : Fin p → Fin q → ℤ := fun i j =>
      if m = 1 then
        if i.1 = 0 then fbc i j - 1
        else if i.1 = 1 then fbc i j - 2
        else if i.1 = 2 then fbc i j - 2
        else fbc i j - 1
      else if i.1 ≤ m then fbc i j - (s - i.1)
      else fbc i j + ((i.1 : ℤ) - m)
    let c : V → V → ℤ := fun x y =>
      match x, y with
      | Sum.inl false, Sum.inr (Sum.inl i) => fab i
      | Sum.inr (Sum.inl i), Sum.inl false => fab i
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (_, j)) => fbc i j
      | Sum.inr (Sum.inr (_, j)), Sum.inr (Sum.inl i) => fbc i j
      | Sum.inl true, Sum.inr (Sum.inr (i, j)) => fdc i j
      | Sum.inr (Sum.inr (i, j)), Sum.inl true => fdc i j
      | _, _ => 0
    ∃ f : Sym2 V → ℤ,
      IsProperEdgeColoring G f ∧ ∀ x y, G.Adj x y → f s(x, y) = c x y := by
  have _ : 4 ≤ q := by omega
  intro p G V s fab fbc fdc c
  rcases h_32 G c (fun x y h => by
    rcases x with (_ | _) | (_ | _) <;> rcases y with (_ | _) | (_ | _) <;>
      rfl) with ⟨f, hf_eq⟩
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hprop : IsProperEdgeColoring G f := by
    rw [h_02]; intro v u₁ u₂ h₁ h₂ hne heq; rw [hf_eq _ _ h₁, hf_eq _ _ h₂] at heq
    rcases v with (_ | _) | (i | ⟨i, j⟩)
    · rcases u₁ with (_ | _) | (i₁ | _) <;> cases h₁
      rcases u₂ with (_ | _) | (i₂ | _) <;> cases h₂
      apply hne; congr 2; apply Fin.ext; dsimp [c, fab] at heq
      exact_mod_cast mul_left_cancel₀ (ne_of_gt hs_pos) heq
    · rcases u₁ with (_ | _) | (_ | ⟨i₁, j₁⟩) <;> cases h₁
      rcases u₂ with (_ | _) | (_ | ⟨i₂, j₂⟩) <;> cases h₂; apply hne; congr 2
      by_cases hm1 : m = 1
      · have hi1 : i₁.1 < 4 := by have := i₁.2; dsimp [p] at this; omega
        have hi2 : i₂.1 < 4 := by have := i₂.2; dsimp [p] at this; omega
        have hj1 := j₁.2; have hj2 := j₂.2
        have hval : ∀ (ii : Fin p) (jj : Fin q), fdc ii jj =
            if ii.1 = 0 then -2 * ((jj.1 : ℤ) + 1) - 1
            else if ii.1 = 1 then (if jj.1 = 0 then -2 else -2 * (jj.1 : ℤ) - 2)
            else if ii.1 = 2 then (if jj.1 = 0 then 0 else 2 * (jj.1 : ℤ) + 2)
            else (if jj.1 ≤ 1 then 2 * (jj.1 : ℤ) + 1 else 2 * (jj.1 : ℤ) + 3) := by
          intro ii jj; dsimp only [fdc, fbc]; simp only [if_pos hm1]; split_ifs <;> omega
        change fdc i₁ j₁ = fdc i₂ j₂ at heq; rw [hval i₁ j₁, hval i₂ j₂] at heq
        rcases i₁ with ⟨iv₁, hi1'⟩; rcases i₂ with ⟨iv₂, hi2'⟩
        rcases j₁ with ⟨jv₁, hj1'⟩; rcases j₂ with ⟨jv₂, hj2'⟩
        dsimp only at heq hi1 hi2 hj1 hj2; split_ifs at heq <;>
          first | omega
                | exact Prod.ext (Fin.ext (show iv₁ = iv₂ by omega))
                    (Fin.ext (show jv₁ = jv₂ by omega))
      · dsimp [c, fdc, fbc] at heq; simp only [if_neg hm1] at heq
        have hi1 : i₁.1 < 2 * (m + 1) := i₁.2; have hi2 : i₂.1 < 2 * (m + 1) := i₂.2
        have hj1 : j₁.1 < q := j₁.2; have hj2 : j₂.1 < q := j₂.2
        have hleft_ub : ∀ (ii : Fin p) (jj : Fin q), ii.1 ≤ m →
            s * (if (m : ℤ) - q + jj.1 < ii.1 then (m : ℤ) - q + jj.1
              else (m : ℤ) - q + jj.1 + 1) - (s - ii.1) ≤ s * m - 1 := by
          intro ii jj hii; have hjj : (jj.1 : ℤ) ≤ q - 1 := by omega
          have ht : (if (m : ℤ) - q + jj.1 < ii.1 then (m : ℤ) - q + jj.1
              else (m : ℤ) - q + jj.1 + 1) ≤ m := by split_ifs <;> omega
          have : (ii.1 : ℤ) ≤ m := by exact_mod_cast hii
          have hm0 := mul_le_mul_of_nonneg_left ht (show (0 : ℤ) ≤ s by dsimp [s]; omega)
          have _ : (ii.1 : ℤ) < s := by dsimp [s]; omega
          omega
        have hright_lb : ∀ (ii : Fin p) (jj : Fin q), ¬ ii.1 ≤ m →
            s * m + 1 ≤ s * (if (m : ℤ) + jj.1 < ii.1 then (m : ℤ) + jj.1
              else (m : ℤ) + jj.1 + 1) + ((ii.1 : ℤ) - m) := by
          intro ii jj hii; have ht : (m : ℤ) ≤ (if (m : ℤ) + jj.1 < ii.1 then (m : ℤ) + jj.1
              else (m : ℤ) + jj.1 + 1) := by split_ifs <;> omega
          have : (m : ℤ) + 1 ≤ ii.1 := by omega
          have hm0 := mul_le_mul_of_nonneg_left ht (show (0 : ℤ) ≤ s by dsimp [s]; omega)
          omega
        by_cases l1 : i₁.1 ≤ m <;> by_cases l2 : i₂.1 ≤ m
        · simp only [if_pos l1, if_pos l2] at heq
          set t1 : ℤ := if (m : ℤ) - q + j₁.1 < i₁.1 then (m : ℤ) - q + j₁.1
            else (m : ℤ) - q + j₁.1 + 1
          set t2 : ℤ := if (m : ℤ) - q + j₂.1 < i₂.1 then (m : ℤ) - q + j₂.1
            else (m : ℤ) - q + j₂.1 + 1
          have hmod : s * (t1 - t2) = (i₂.1 : ℤ) - i₁.1 := by rw [mul_sub]; omega
          have habs : |(i₂.1 : ℤ) - i₁.1| < s := by rw [abs_lt]; dsimp [s]; omega
          have ht12 : t1 = t2 := by
            by_contra hne_t; have h1 : (1 : ℤ) ≤ |t1 - t2| := Int.one_le_abs (sub_ne_zero.2 hne_t)
            have h2 : s ≤ |s * (t1 - t2)| := by
              rw [abs_mul, abs_of_pos hs_pos]; exact le_mul_of_one_le_right hs_pos.le h1
            rw [hmod] at h2; omega
          have _ : s * (t1 - t2) = 0 := by rw [ht12, sub_self, mul_zero]
          have hie : i₁ = i₂ := Fin.ext (by omega); subst hie
          refine Prod.ext rfl (Fin.ext (show j₁.1 = j₂.1 by
            dsimp only [t1, t2] at ht12; split_ifs at ht12 <;> omega))
        · simp only [if_pos l1, if_neg l2] at heq
          have := hleft_ub i₁ j₁ l1; have := hright_lb i₂ j₂ l2; omega
        · simp only [if_neg l1, if_pos l2] at heq
          have := hright_lb i₁ j₁ l1; have := hleft_ub i₂ j₂ l2; omega
        · simp only [if_neg l1, if_neg l2] at heq
          set t1 : ℤ := if (m : ℤ) + j₁.1 < i₁.1 then (m : ℤ) + j₁.1 else (m : ℤ) + j₁.1 + 1
          set t2 : ℤ := if (m : ℤ) + j₂.1 < i₂.1 then (m : ℤ) + j₂.1 else (m : ℤ) + j₂.1 + 1
          have hmod : s * (t1 - t2) = (i₂.1 : ℤ) - i₁.1 := by rw [mul_sub]; omega
          have ht12 : t1 = t2 := by
            by_contra hne_t; have h1 : (1 : ℤ) ≤ |t1 - t2| := Int.one_le_abs (sub_ne_zero.2 hne_t)
            have h2 : s ≤ |s * (t1 - t2)| := by
              rw [abs_mul, abs_of_pos hs_pos]; exact le_mul_of_one_le_right hs_pos.le h1
            have h3 : |(i₂.1 : ℤ) - i₁.1| < s := by rw [abs_lt]; dsimp [s]; omega
            rw [hmod] at h2; omega
          have _ : s * (t1 - t2) = 0 := by rw [ht12, sub_self, mul_zero]
          have hie : i₁ = i₂ := Fin.ext (by omega); subst hie
          refine Prod.ext rfl (Fin.ext (show j₁.1 = j₂.1 by
            dsimp only [t1, t2] at ht12; split_ifs at ht12 <;> omega))
    · have hbc_ne_ab : ∀ j : Fin q, fbc i j ≠ fab i := fun j => by
        dsimp [fbc, fab]; by_cases hm1 : m = 1
        · have hs2 : s = 2 := by dsimp only [s]; omega
          rw [if_pos hm1, hs2]; split_ifs <;> omega
        · simp only [if_neg hm1]
          by_cases hi : i.1 ≤ m <;> simp only [hi, ↓reduceIte] <;> intro he <;>
            (have := mul_left_cancel₀ (ne_of_gt hs_pos) he; split_ifs at this <;> omega)
      have hbc_inj : Function.Injective (fbc i) := fun j₁ j₂ he => Fin.ext (by
        dsimp [fbc] at he; by_cases hm1 : m = 1
        · simp only [if_pos hm1] at he; split_ifs at he <;> omega
        · simp only [if_neg hm1] at he
          by_cases hi : i.1 ≤ m <;> simp only [hi, ↓reduceIte] at he <;>
            (have := mul_left_cancel₀ (ne_of_gt hs_pos) he; split_ifs at this <;> omega))
      rcases u₁ with (_ | _) | (_ | ⟨i₁, j₁⟩)
      swap
      · exact h₁.elim
      swap
      · exact h₁.elim
      · rcases u₂ with (_ | _) | (_ | ⟨i₂, j₂⟩)
        swap
        · exact h₂.elim
        swap
        · exact h₂.elim
        · exact hne rfl
        · exact hbc_ne_ab j₂ heq.symm
      · rcases h₁ with rfl
        rcases u₂ with (_ | _) | (_ | ⟨i₂, j₂⟩)
        swap
        · exact h₂.elim
        swap
        · exact h₂.elim
        · exact hbc_ne_ab j₁ heq
        · rcases h₂ with rfl; exact hne (by rw [hbc_inj heq])
    · have hne_cd : fbc i j ≠ fdc i j := by
        have := i.2; dsimp [fdc, s, p] at this ⊢; split_ifs <;> omega
      rcases u₁ with (_ | _) | (i₁ | _)
      · exact h₁.elim
      · rcases u₂ with (_ | _) | (i₂ | _)
        · exact h₂.elim
        · exact hne rfl
        · rcases h₂ with rfl; exact hne_cd heq.symm
        · exact h₂.elim
      · rcases h₁ with rfl; rcases u₂ with (_ | _) | (i₂ | _)
        · exact h₂.elim
        · exact hne_cd heq
        · rcases h₂ with rfl; exact hne rfl
        · exact h₂.elim
      · exact h₁.elim
  exact ⟨f, hprop, hf_eq⟩
private lemma h_78 (m q : ℕ) (hm : 1 ≤ m) (hqm : m + 3 ≤ q) :
    weakLocalDef (hertzGraph (2 * (m + 1)) q) ≤ m := by
  let p := 2 * (m + 1)
  let G := hertzGraph p q
  let V := Bool ⊕ Fin p ⊕ (Fin p × Fin q)
  let s : ℤ := (m : ℤ) + 1; let fab : Fin p → ℤ := fun i => s * i.1
  let fbc : Fin p → Fin q → ℤ := fun i j =>
    if m = 1 then
      if i.1 = 0 then -2 * ((j.1 : ℤ) + 1)
      else if i.1 = 1 then 2 * (if j.1 = 0 then 0 else -(j.1 : ℤ))
      else if i.1 = 2 then 2 * (if j.1 = 0 then 1 else (j.1 : ℤ) + 2)
      else 2 * (if j.1 ≤ 1 then (j.1 : ℤ) + 1 else (j.1 : ℤ) + 2)
    else if i.1 ≤ m then
      let t0 : ℤ := (m : ℤ) - q + j.1
      s * (if t0 < i.1 then t0 else t0 + 1)
    else
      let t0 : ℤ := (m : ℤ) + j.1
      s * (if t0 < i.1 then t0 else t0 + 1)
  let fdc : Fin p → Fin q → ℤ := fun i j =>
    if m = 1 then
      if i.1 = 0 then fbc i j - 1
      else if i.1 = 1 then fbc i j - 2
      else if i.1 = 2 then fbc i j - 2
      else fbc i j - 1
    else if i.1 ≤ m then fbc i j - (s - i.1)
    else fbc i j + ((i.1 : ℤ) - m)
  let c : V → V → ℤ := fun x y =>
    match x, y with
    | Sum.inl false, Sum.inr (Sum.inl i) => fab i
    | Sum.inr (Sum.inl i), Sum.inl false => fab i
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (_, j)) => fbc i j
    | Sum.inr (Sum.inr (_, j)), Sum.inr (Sum.inl i) => fbc i j
    | Sum.inl true, Sum.inr (Sum.inr (i, j)) => fdc i j
    | Sum.inr (Sum.inr (i, j)), Sum.inl true => fdc i j
    | _, _ => 0
  rcases h_79 m q hm hqm with ⟨f, hprop, hf_eq⟩
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hap_wloc : ∀ (A : Set ℤ) (lo hi : ℤ), A = {z : ℤ | ∃ t : ℤ, lo ≤ t ∧ t ≤ hi ∧ z = s * t} →
      SetWeakLocalDefLe A m := by
    intro A lo hi hA a ha b hb x hax hxb; rw [hA] at ha hb ⊢
    rcases ha with ⟨ta, hta₁, _, rfl⟩; rcases hb with ⟨tb, _, htb₂, rfl⟩
    let t : ℤ := (x + m) / s; have hrem : 0 ≤ (x + m) % s ∧ (x + m) % s < s :=
      ⟨Int.emod_nonneg _ (ne_of_gt hs_pos), Int.emod_lt_of_pos _ hs_pos⟩
    have hdiv : s * t + (x + m) % s = x + m := Int.mul_ediv_add_emod (x + m) s
    have hxt : x ≤ s * t ∧ s * t ≤ x + m := by
      have hs' : s = (m : ℤ) + 1 := rfl; have hdt : s * t + (x + m) % s = x + m := hdiv; omega
    have htlo : lo ≤ t := by
      by_contra h; have h1 := mul_le_mul_of_nonneg_left (show t + 1 ≤ ta by omega) hs_pos.le
      rw [mul_add, mul_one] at h1; omega
    have hthi : t ≤ hi := by
      by_contra h; have h1 := mul_le_mul_of_nonneg_left (show tb + 1 ≤ t by omega) hs_pos.le
      rw [mul_add, mul_one] at h1; omega
    exact ⟨s * t, ⟨t, htlo, hthi, rfl⟩, hxt.1, hxt.2⟩
  refine h_44 G hprop fun v => ?_
  rcases v with (_ | _) | (i | ⟨i, j⟩)
  · refine hap_wloc _ 0 (p - 1) ?_
    ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases x with (_ | _) | (i | _) <;> cases hx
      exact ⟨i.1, Nat.cast_nonneg _, by have := i.2; omega, hf_eq _ _ trivial⟩
    · rintro ⟨t, h1, h2, rfl⟩
      let ii : Fin p := ⟨t.toNat, by omega⟩; refine ⟨Sum.inr (Sum.inl ii), trivial, ?_⟩
      rw [hf_eq (Sum.inl false) (Sum.inr (Sum.inl ii)) trivial]; dsimp [c, fab, ii]
      congr 1; omega
  · intro a ha b hb x hax hxb; rcases ha with ⟨xa, hxa, rfl⟩; rcases hb with ⟨xb, hxb', rfl⟩
    rcases xa with (_ | _) | (_ | ⟨ia, ja⟩) <;> cases hxa
    rcases xb with (_ | _) | (_ | ⟨ib, jb⟩) <;> cases hxb'
    rw [hf_eq (Sum.inl true) (Sum.inr (Sum.inr (ia, ja))) trivial] at hax
    rw [hf_eq (Sum.inl true) (Sum.inr (Sum.inr (ib, jb))) trivial] at hxb
    have hmem_d : ∀ ii : Fin p, ∀ jj : Fin q, fdc ii jj ∈ incidentColors G f (Sum.inl true) :=
      fun ii jj => ⟨Sum.inr (Sum.inr (ii, jj)), trivial, hf_eq _ _ trivial⟩
    by_cases hm1 : m = 1
    · subst hm1; have hlo : -2 * (q : ℤ) - 1 ≤ x := by
        have := ja.2; have : ia.1 < 4 := ia.2
        dsimp [c, fdc, fbc] at hax; split_ifs at hax <;> omega
      have nhi : x + 1 < 2 * (q : ℤ) + 2 := by
        have := jb.2; have : ib.1 < 4 := ib.2
        dsimp [c, fdc, fbc] at hxb; split_ifs at hxb <;> omega
      have hin : ∀ z : ℤ, -2 * (q : ℤ) - 1 ≤ z → z ≤ 2 * q + 1 →
          z ≠ -1 → z ≠ 2 → z ≠ 5 → z ∈ incidentColors G f (Sum.inl true) := by
        intro z hz1 hz2 hn1 hn2 hn5; by_cases hneg : z ≤ -2
        · by_cases hpz : z % 2 ≠ 0
          · convert hmem_d ⟨0, by dsimp [p]; omega⟩ ⟨((-z - 3) / 2).toNat, by omega⟩ using 1
            dsimp [fdc, fbc]; omega
          · by_cases hzm2 : z = -2
            · subst hzm2; exact hmem_d ⟨1, by dsimp [p]; omega⟩ ⟨0, by omega⟩
            · let k : ℕ := ((-z - 2) / 2).toNat
              have hk : k ≠ 0 ∧ (k : ℤ) = (-z - 2) / 2 := ⟨by omega, Int.toNat_of_nonneg (by omega)⟩
              have he : fdc ⟨1, by dsimp [p]; omega⟩ ⟨k, by omega⟩ = z := by
                dsimp only [fdc, fbc]; simp only [↓reduceIte, one_ne_zero, hk.1, hk.2]; omega
              exact he ▸ hmem_d ⟨1, by dsimp [p]; omega⟩ ⟨k, by omega⟩
        · by_cases hze : z % 2 = 0
          · by_cases hz0 : z = 0
            · subst hz0; exact hmem_d ⟨2, by dsimp [p]; omega⟩ ⟨0, by omega⟩
            · convert hmem_d ⟨2, by dsimp [p]; omega⟩ ⟨(z / 2 - 1).toNat, by omega⟩ using 1
              dsimp [fdc, fbc]; split_ifs <;> omega
          · by_cases hz3 : z ≤ 3
            · convert hmem_d ⟨3, by dsimp [p]; omega⟩ ⟨((z - 1) / 2).toNat, by omega⟩ using 1
              dsimp [fdc, fbc]; split_ifs <;> omega
            · convert hmem_d ⟨3, by dsimp [p]; omega⟩ ⟨((z - 3) / 2).toNat, by omega⟩ using 1
              dsimp [fdc, fbc]; split_ifs <;> omega
      have hxhi : x ≤ 2 * (q : ℤ) := by omega
      by_cases hbad : x = -1 ∨ x = 2 ∨ x = 5
      · rcases hbad with rfl | rfl | rfl <;>
          exact ⟨_, hin _ (by omega) (by omega) (by omega) (by omega) (by omega), by omega, le_rfl⟩
      · exact ⟨x, hin x hlo (by omega) (by omega) (by omega) (by omega), le_rfl, by omega⟩
    · have hm2 : 2 ≤ m := by omega
      have hlo : s * ((m : ℤ) - q - 1) ≤ x := by
        have : (0 : ℤ) ≤ ja.1 := Nat.cast_nonneg _; have : ia.1 < 2 * (m + 1) := ia.2
        dsimp [c, fdc, fbc] at hax; simp only [if_neg hm1] at hax; by_cases la : ia.1 ≤ m
        · simp only [if_pos la] at hax
          have ht : (m : ℤ) - q ≤ (if (m : ℤ) - q + ja.1 < ia.1 then (m : ℤ) - q + ja.1
              else (m : ℤ) - q + ja.1 + 1) := by split_ifs <;> omega
          have h1 := mul_le_mul_of_nonneg_left ht hs_pos.le
          have h2 : s * ((m : ℤ) - q - 1) = s * ((m : ℤ) - q) - s := by rw [mul_sub, mul_one]
          have _ : (0 : ℤ) ≤ ia.1 := Nat.cast_nonneg _; linarith
        · simp only [if_neg la] at hax
          have ht : (m : ℤ) ≤ (if (m : ℤ) + ja.1 < ia.1 then (m : ℤ) + ja.1
              else (m : ℤ) + ja.1 + 1) := by split_ifs <;> omega
          have h1 := mul_le_mul_of_nonneg_left
            (show (m : ℤ) - q - 1 ≤ _ from le_trans (by omega) ht) hs_pos.le
          have _ : (m : ℤ) ≤ ia.1 := by omega
          linarith
      have nhi : x + 1 < s * ((m : ℤ) + q + 1) + 1 := by
        have : jb.1 < q := jb.2; have : ib.1 < 2 * (m + 1) := ib.2
        dsimp [c, fdc, fbc] at hxb; simp only [if_neg hm1] at hxb; by_cases lb : ib.1 ≤ m
        · simp only [if_pos lb] at hxb
          have ht : (if (m : ℤ) - q + jb.1 < ib.1 then (m : ℤ) - q + jb.1
              else (m : ℤ) - q + jb.1 + 1) ≤ m := by split_ifs <;> omega
          have h1 := mul_le_mul_of_nonneg_left
            (show _ ≤ (m : ℤ) + q + 1 from ht.trans (by omega)) hs_pos.le
          have _ : (0 : ℤ) ≤ s - ib.1 := by dsimp [s]; omega
          linarith
        · simp only [if_neg lb] at hxb
          have ht : (if (m : ℤ) + jb.1 < ib.1 then (m : ℤ) + jb.1
              else (m : ℤ) + jb.1 + 1) ≤ (m : ℤ) + q := by split_ifs <;> omega
          have h1 := mul_le_mul_of_nonneg_left ht hs_pos.le
          have h2 : s * ((m : ℤ) + q + 1) = s * ((m : ℤ) + q) + s := by rw [mul_add, mul_one]
          have _ : (ib.1 : ℤ) - m ≤ s := by dsimp [s]; omega
          linarith
      have hleft_mem : ∀ z : ℤ, s * ((m : ℤ) - q - 1) ≤ z → z ≤ s * m - 1 →
          z % s ≠ z / s + 1 → z ∈ incidentColors G f (Sum.inl true) := by
        intro z hz1 hz2 hnh; let r0 := z % s; let t := z / s + 1; have hr0 : 0 ≤ r0 ∧ r0 < s :=
          ⟨Int.emod_nonneg z (ne_of_gt hs_pos), Int.emod_lt_of_pos z hs_pos⟩
        have hz_eq : s * (t - 1) + r0 = z := by
          dsimp only [t, r0]; rw [add_sub_cancel_right]; exact Int.mul_ediv_add_emod z s
        have ht1 : (m : ℤ) - q ≤ t := by
          by_contra h; have h' : t - 1 ≤ (m : ℤ) - q - 2 := by omega
          have := mul_le_mul_of_nonneg_left h' hs_pos.le; linarith
        have ht2 : t ≤ m := by
          by_contra h; have h' : (m : ℤ) ≤ t - 1 := by omega
          have := mul_le_mul_of_nonneg_left h' (le_of_lt hs_pos); omega
        let ii : Fin p := ⟨r0.toNat, by dsimp [p, s] at hr0 ⊢; omega⟩
        have hii_val : (ii.1 : ℤ) = r0 := Int.toNat_of_nonneg hr0.1
        have htne : t ≠ ii.1 := fun h => hnh (hii_val.symm.trans h.symm)
        let jj : Fin q := ⟨(if t < ii.1 then t - ((m : ℤ) - q)
          else t - 1 - ((m : ℤ) - q)).toNat, by split_ifs <;> omega⟩
        convert hmem_d ii jj using 1
        have hle_i : ii.1 ≤ m := by dsimp [ii]; dsimp [s] at hr0; omega
        dsimp [fdc, fbc]; simp only [if_neg hm1, if_pos hle_i]
        have hjj : (if (m : ℤ) - q + jj.1 < ii.1 then (m : ℤ) - q + jj.1
            else (m : ℤ) - q + jj.1 + 1) = t := by
          dsimp [jj]; split_ifs <;> omega
        rw [hjj, hii_val]; linarith
      have hright_mem : ∀ z : ℤ, s * m + 1 ≤ z → z ≤ s * ((m : ℤ) + q + 1) →
          (z - 1) % s + 1 + m ≠ (z - 1) / s → z ∈ incidentColors G f (Sum.inl true) := by
        intro z hz1 hz2 hnh; let u := (z - 1) % s
        let t := (z - 1) / s; have hu : 0 ≤ u ∧ u < s :=
          ⟨Int.emod_nonneg _ (ne_of_gt hs_pos), Int.emod_lt_of_pos _ hs_pos⟩
        have hz_eq : s * t + (u + 1) = z := by
          have := Int.mul_ediv_add_emod (z - 1) s; dsimp [u, t]; omega
        have ht1 : (m : ℤ) ≤ t := by
          by_contra h; have h' : t ≤ (m : ℤ) - 1 := by omega
          have := mul_le_mul_of_nonneg_left h' hs_pos.le; linarith
        have ht2 : t ≤ (m : ℤ) + q := by
          by_contra h; have h' : (m : ℤ) + q + 1 ≤ t := by omega
          have := mul_le_mul_of_nonneg_left h' (le_of_lt hs_pos); omega
        let ii : Fin p := ⟨(u + 1 + m).toNat, by dsimp [p, s] at hu ⊢; omega⟩
        have hii_val : (ii.1 : ℤ) = u + 1 + m := Int.toNat_of_nonneg (by omega)
        have htne : t ≠ ii.1 := fun h => hnh (hii_val.symm.trans h.symm)
        let jj : Fin q := ⟨(if t < ii.1 then t - m else t - 1 - m).toNat, by split_ifs <;> omega⟩
        convert hmem_d ii jj using 1
        have hgt_i : ¬ ii.1 ≤ m := by dsimp [ii]; omega
        dsimp [fdc, fbc]; simp only [if_neg hm1, if_neg hgt_i]
        have hjj : (if (m : ℤ) + jj.1 < ii.1 then (m : ℤ) + jj.1
            else (m : ℤ) + jj.1 + 1) = t := by
          dsimp [jj]; split_ifs <;> omega
        rw [hjj, hii_val]; linarith
      have hhi' : x + m < s * ((m : ℤ) + q + 1) + 1 := by
        have : (jb.1 : ℤ) ≤ q - 1 := by omega
        have : ib.1 < 2 * (m + 1) := ib.2; dsimp [c, fdc, fbc] at hxb; simp only [if_neg hm1] at hxb
        by_cases lb : ib.1 ≤ m
        · simp only [if_pos lb] at hxb
          have ht : (if (m : ℤ) - q + jb.1 < ib.1 then (m : ℤ) - q + jb.1
              else (m : ℤ) - q + jb.1 + 1) ≤ m := by split_ifs <;> omega
          have _ := mul_le_mul_of_nonneg_left ht hs_pos.le
          have _ : (ib.1 : ℤ) ≤ m := Int.ofNat_le.2 lb; have _ : s = (m : ℤ) + 1 := rfl; linarith
        · simp only [if_neg lb] at hxb
          have ht : (if (m : ℤ) + jb.1 < ib.1 then (m : ℤ) + jb.1
              else (m : ℤ) + jb.1 + 1) ≤ (m : ℤ) + q := by split_ifs <;> omega
          have _ := mul_le_mul_of_nonneg_left ht hs_pos.le
          have _ : (ib.1 : ℤ) - m ≤ s := by dsimp [s]; omega
          linarith
      have hne_one {u : ℤ} (h : (s + 1) * u = 1) : False := by
        have hs3 : (2 : ℤ) ≤ s + 1 := by dsimp [s]; omega
        rcases lt_trichotomy u 0 with hn | rfl | hp0
        · have := mul_neg_of_pos_of_neg (by omega : (0 : ℤ) < s + 1) hn; omega
        · rw [mul_zero] at h; omega
        · have h1 := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ u) (by omega : (0 : ℤ) ≤ s + 1)
          rw [mul_one] at h1; omega
      have hno_consec_L : ∀ z : ℤ, z % s = z / s + 1 → (z + 1) % s ≠ (z + 1) / s + 1 := by
        intro z h1 h2; have e1 := Int.mul_ediv_add_emod z s
        have e2 := Int.mul_ediv_add_emod (z + 1) s; rw [h1] at e1; rw [h2] at e2
        exact hne_one (u := (z + 1) / s - z / s) (by rw [mul_sub]; linarith)
      have hno_consec_R : ∀ z : ℤ, (z - 1) % s + 1 + m = (z - 1) / s → z % s + 1 + m ≠ z / s := by
        intro z h1 h2; have e1 := Int.mul_ediv_add_emod (z - 1) s
        have e2 := Int.mul_ediv_add_emod z s
        have h1' : s * ((z - 1) % s + 1 + m) = s * ((z - 1) / s) := congrArg (s * ·) h1
        have h2' : s * (z % s + 1 + m) = s * (z / s) := congrArg (s * ·) h2
        exact hne_one (u := z % s - (z - 1) % s) (by linarith)
      by_cases hx_left : x + 1 ≤ s * m - 1
      · by_cases hh : x % s ≠ x / s + 1
        · exact ⟨x, hleft_mem x hlo (by omega) hh, le_rfl, by omega⟩
        · exact ⟨x + 1, hleft_mem (x + 1) (by omega) hx_left
            (hno_consec_L x (Classical.not_not.1 hh)), by omega, by omega⟩
      · by_cases hx_seam : x ≤ s * m
        · have hz : s * m + 1 ≤ x + m := by omega
          have hok1 : ((s * m + 1) - 1) % s + 1 + m ≠ ((s * m + 1) - 1) / s := by
            have hq1 : (s * m) / s = m := Int.mul_ediv_cancel_left m (ne_of_gt hs_pos)
            have hr1 : (s * m) % s = 0 := Int.mul_emod_right s m
            simp [hq1, hr1]
          exact ⟨s * m + 1, hright_mem (s * m + 1) le_rfl (by
            have h1 := mul_le_mul_of_nonneg_left
              (show (m : ℤ) + 1 ≤ (m : ℤ) + q + 1 by omega) hs_pos.le
            have h2 : s * ((m : ℤ) + 1) = s * m + s := by rw [mul_add, mul_one]
            omega) hok1, by omega, hz⟩
        · by_cases htop : x + 1 ≤ s * ((m : ℤ) + q + 1)
          · by_cases hh : (x - 1) % s + 1 + m ≠ (x - 1) / s
            · exact ⟨x, hright_mem x (by omega) (by omega) hh, le_rfl, by omega⟩
            · exact ⟨x + 1, hright_mem (x + 1) (by omega) htop
                (by simpa only [add_sub_cancel_right] using
                  hno_consec_R x (Classical.not_not.1 hh)), by omega, by omega⟩
          · have hxe : x = s * ((m : ℤ) + q + 1) := by omega
            subst hxe; have hok_top : (s * ((m : ℤ) + q + 1) - 1) % s + 1 + m ≠
                (s * ((m : ℤ) + q + 1) - 1) / s := by
              have he : s * ((m : ℤ) + q + 1) - 1 = s * ((m : ℤ) + q) + m := by
                dsimp [s]; ring
              rw [he, Int.mul_add_ediv_left _ _ (ne_of_gt hs_pos), Int.mul_add_emod_self_left,
                Int.ediv_eq_zero_of_lt (by omega) (by dsimp [s]; omega),
                Int.emod_eq_of_lt (by omega) (by dsimp [s]; omega)]
              omega
            exact ⟨_, hright_mem _ (by
              have h1 := mul_le_mul_of_nonneg_left
                (show (m : ℤ) + 1 ≤ (m : ℤ) + q + 1 by omega) hs_pos.le
              have h2 : s * ((m : ℤ) + 1) = s * m + s := by rw [mul_add, mul_one]
              omega) le_rfl hok_top, le_rfl, by omega⟩
  · have hset : incidentColors G f (Sum.inr (Sum.inl i)) =
        {z : ℤ | z = fab i ∨ ∃ j : Fin q, z = fbc i j} := by
      ext z; simp only [incidentColors, Set.mem_ofPred_eq]; constructor
      · rintro ⟨(_ | _) | (_ | ⟨_, j⟩), hx, rfl⟩
        · exact Or.inl (hf_eq (Sum.inr (Sum.inl i)) (Sum.inl false) trivial)
        · exact hx.elim
        · exact hx.elim
        · rcases hx with rfl
          exact Or.inr ⟨j, hf_eq (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (i, j))) rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Sum.inl false, trivial, hf_eq (Sum.inr (Sum.inl i)) (Sum.inl false) trivial⟩
        · exact ⟨Sum.inr (Sum.inr (i, j)), rfl,
            hf_eq (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr (i, j))) rfl⟩
    let lo : ℤ := if m = 1 then (if i.1 = 0 then -(q : ℤ) else if i.1 = 1 then 1 - q else 1)
      else if i.1 ≤ m then (m : ℤ) - q else m
    refine hap_wloc _ lo (lo + q) (hset.trans ?_)
    have hi_bd : i.1 < 2 * (m + 1) := i.2; have hsm : s = (m : ℤ) + 1 := rfl; ext z; constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨i.1, by dsimp only [lo]; split_ifs <;> omega,
          by dsimp only [lo]; split_ifs <;> omega, rfl⟩
      · have hj := j.2; by_cases hm1 : m = 1
        · dsimp only [fbc, lo]; rw [hsm]; simp only [hm1, ↓reduceIte]
          rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with hi | hi | hi | hi <;>
            simp only [hi, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              Nat.reduceEqDiff]
          · exact ⟨-((j.1 : ℤ) + 1), by omega, by omega, by omega⟩
          · exact ⟨if j.1 = 0 then 0 else -(j.1 : ℤ),
              by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩
          · exact ⟨if j.1 = 0 then 1 else (j.1 : ℤ) + 2,
              by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩
          · exact ⟨if j.1 ≤ 1 then (j.1 : ℤ) + 1 else (j.1 : ℤ) + 2,
              by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩
        · dsimp only [fbc, lo]; simp only [hm1, ↓reduceIte]
          by_cases hi : i.1 ≤ m <;> simp only [hi, ↓reduceIte] <;>
            exact ⟨_, by split_ifs <;> omega, by split_ifs <;> omega, rfl⟩
    · rintro ⟨t, h1, h2, rfl⟩
      by_cases hti : t = i.1
      · exact Or.inl (by dsimp only [fab]; rw [hti])
      · right; by_cases hm1 : m = 1
        · dsimp only [lo] at h1 h2; dsimp only [fbc]; rw [hsm]
          simp only [hm1, ↓reduceIte] at h1 h2 ⊢
          rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with hi | hi | hi | hi <;>
            simp only [hi, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              Nat.reduceEqDiff] at h1 h2 ⊢
          · exact ⟨⟨(-t - 1).toNat, by omega⟩, by dsimp only; omega⟩
          · exact ⟨⟨if t = 0 then 0 else (-t).toNat, by split_ifs <;> omega⟩,
              by dsimp only; split_ifs <;> omega⟩
          · exact ⟨⟨if t = 1 then 0 else (t - 2).toNat, by split_ifs <;> omega⟩,
              by dsimp only; split_ifs <;> omega⟩
          · exact ⟨⟨if t ≤ 2 then (t - 1).toNat else (t - 2).toNat, by split_ifs <;> omega⟩,
              by dsimp only; split_ifs <;> omega⟩
        · dsimp only [lo] at h1 h2; dsimp only [fbc]; simp only [hm1, ↓reduceIte] at h1 h2 ⊢
          by_cases hi : i.1 ≤ m <;> simp only [hi, ↓reduceIte] at h1 h2 ⊢
          · exact ⟨⟨(if t < i.1 then t - ((m : ℤ) - q) else t - 1 - ((m : ℤ) - q)).toNat,
              by split_ifs <;> omega⟩, by dsimp only; congr 1; split_ifs <;> omega⟩
          · exact ⟨⟨(if t < i.1 then t - m else t - 1 - m).toNat,
              by split_ifs <;> omega⟩, by dsimp only; congr 1; split_ifs <;> omega⟩
  · intro a ha b hb x hax hxb; have hpair : ∀ z ∈ incidentColors G f (Sum.inr (Sum.inr (i, j))),
        z = fbc i j ∨ z = fdc i j := by
      rintro z ⟨w, hw, rfl⟩
      rcases w with (_ | _) | (i' | _)
      · exact hw.elim
      · exact Or.inr (hf_eq _ _ trivial)
      · rcases hw with rfl; exact Or.inl (hf_eq _ _ rfl)
      · exact hw.elim
    have hdiff : -(m : ℤ) - 1 ≤ fdc i j - fbc i j ∧ fdc i j - fbc i j ≤ m + 1 := by
      have d1 (z : ℤ) (ii : ℕ) (hi : ii < 2 * (m + 1)) (w : ℤ)
          (hw : w = if m = 1 then
            if ii = 0 then z - 1 else if ii = 1 then z - 2 else if ii = 2 then z - 2 else z - 1
          else if ii ≤ m then z - ((m : ℤ) + 1 - ii) else z + ((ii : ℤ) - m)) :
          -(m : ℤ) - 1 ≤ w - z ∧ w - z ≤ m + 1 := by
        split_ifs at hw <;> omega
      exact d1 (fbc i j) i.1 i.2 (fdc i j) rfl
    have hgap_ab : ∀ x y u v : ℤ, -(m : ℤ) - 1 ≤ x - y ∧ x - y ≤ m + 1 →
        (u = y ∨ u = x) → (v = y ∨ v = x) → v - 1 ≤ u + m := by
      rintro x y u v ⟨_, _⟩ (rfl | rfl) (rfl | rfl) <;> omega
    have hlo_ab := hgap_ab (fdc i j) (fbc i j) a b hdiff (hpair a ha) (hpair b hb)
    exact ⟨a, ha, by omega, by omega⟩

open Finset in
open SimpleGraph in
/-- **Exact two-fan weak local deficiency of Hertz graphs (`def_wloc(H_{2(m+1), q}) = m`)**: for
every `m >= 1` and every `q >= (2 * m^2 + 3 * m + 1) / 2 + 1`, the Hertz bipartite graph
`H_{2 * (m + 1), q}` has exact weak local deficiency `m`. -/
theorem hertz_twoFan_exact_weakLocalDef (m q : ℕ) (hm : 1 ≤ m)
    (hq : (2 * m ^ 2 + 3 * m + 1) / 2 + 1 ≤ q) :
    weakLocalDef (hertzGraph (2 * (m + 1)) q) = m := by
  classical
  let p := 2 * (m + 1)
  let G := hertzGraph p q
  let V := Bool ⊕ Fin p ⊕ (Fin p × Fin q)
  have hqm : m + 3 ≤ q := by
    have : 2 * m ≤ 2 * m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_self m)
    have : 2 * m + 4 ≤ 2 * m ^ 2 + 3 * m + 1 := by omega
    omega
  have hlt_lb : m * (p + 2 * q + 1) + 1 < p * q := by
    dsimp [p]
    have e1 : m * (2 * (m + 1) + 2 * q + 1) + 1 = 2 * m * q + (2 * m ^ 2 + 3 * m + 1) := by ring
    have e2 : 2 * (m + 1) * q = 2 * m * q + 2 * q := by rw [mul_add, mul_one, add_mul]
    omega
  have hge : m ≤ weakLocalDef G := by
    by_contra hlt; rcases h_10 G with ⟨f, hf, hfw⟩
    have hfw' : ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) (m - 1) :=
      fun v a ha b hb x hax hxb => by
        rcases hfw v a ha b hb x hax (by omega) with ⟨c, hc, h1, h2⟩; exact ⟨c, hc, h1, by omega⟩
    let Sd := incidentColorFinset G f (Sum.inl true)
    have hdeg_d : G.degree (Sum.inl true) = p * q := by
      rw [← card_neighborFinset_eq_degree]; have : G.neighborFinset (Sum.inl true) =
          univ.image (fun ij : Fin p × Fin q => (Sum.inr (Sum.inr ij) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; trivial⟩
        rcases x with (_ | _) | (_ | v)
        exacts [h.elim, h.elim, h.elim, mem_image_of_mem _ (mem_univ v)]
      rw [this, card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]; simp
    have hSdc : Sd.card = p * q := by rw [card_icf G hf, hdeg_d]
    have hne : Sd.Nonempty := card_pos.1 (by rw [hSdc]; exact Nat.mul_pos (by omega) (by omega))
    rcases (h_40 G f (Sum.inl true) _).1 (Sd.min'_mem hne) with
      ⟨x₁, hx₁, hmin⟩
    rcases (h_40 G f (Sum.inl true) _).1 (Sd.max'_mem hne) with
      ⟨x₂, hx₂, hmax⟩
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ : ∃ ij, x₁ = Sum.inr (Sum.inr ij) := by
      rcases x₁ with (_ | _) | (_ | ij) <;> cases hx₁; exact ⟨ij, rfl⟩
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ : ∃ ij, x₂ = Sum.inr (Sum.inr ij) := by
      rcases x₂ with (_ | _) | (_ | ij) <;> cases hx₂; exact ⟨ij, rfl⟩
    have hgap : (p * q : ℤ) - 1 ≤ f s(Sum.inl true, Sum.inr (Sum.inr (i₂, j₂))) -
        f s(Sum.inl true, Sum.inr (Sum.inr (i₁, j₁))) := by
      rw [hmin, hmax]
      have hc := card_le_card (show Sd ⊆ Finset.Icc (Sd.min' hne) (Sd.max' hne) from
        fun c hc => mem_Icc.2 ⟨Sd.min'_le c hc, Sd.le_max' c hc⟩)
      rw [Int.card_Icc, hSdc] at hc; have := Sd.min'_le _ (Sd.max'_mem hne); omega
    have hvsp : ∀ v u w, G.Adj v u → G.Adj v w →
        f s(v, w) - f s(v, u) ≤ (m : ℤ) * ((G.degree v : ℤ) - 1) := by
      intro v u w hu hw
      have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
        ext c; exact h_40 G f v c
      have hs := h_07 (hset.symm ▸ hfw' v)
        ((h_40 G f v _).2 ⟨u, hu, rfl⟩)
        ((h_40 G f v _).2 ⟨w, hw, rfl⟩)
      rw [card_icf G hf v, show ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) by omega] at hs; exact hs
    have hda : G.degree (Sum.inl false) ≤ p := by
      rw [← card_neighborFinset_eq_degree]; have : G.neighborFinset (Sum.inl false) =
          univ.image (fun i : Fin p => (Sum.inr (Sum.inl i) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; trivial⟩
        rcases x with (_ | _) | (v | _)
        exacts [h.elim, h.elim, mem_image_of_mem _ (mem_univ v), h.elim]
      rw [this, card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)), card_fin]
    have hdb : ∀ i : Fin p, G.degree (Sum.inr (Sum.inl i)) ≤ q + 1 := fun i => by
      rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inr (Sum.inl i)) =
          insert (Sum.inl false) (univ.image fun j : Fin q =>
            (Sum.inr (Sum.inr (i, j)) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases x with (_ | _) | (_ | ⟨_, j'⟩)
          · exact mem_insert_self _ _
          · cases h
          · cases h
          · cases h; exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j'))
        · rcases mem_insert.1 h with rfl | h
          · trivial
          · rcases mem_image.1 h with ⟨_, _, rfl⟩; rfl
      rw [this]; exact (card_insert_le _ _).trans
        (by have := card_image_le
              (s := (univ : Finset (Fin q)))
              (f := fun j : Fin q => (Sum.inr (Sum.inr (i, j)) : V)); simp at this ⊢; omega)
    have hdc : ∀ ij : Fin p × Fin q, G.degree (Sum.inr (Sum.inr ij)) ≤ 2 := fun ⟨i, j⟩ => by
      rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inr (Sum.inr (i, j))) = {Sum.inr (Sum.inl i), Sum.inl true} := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases x with (_ | _) | (_ | _)
          · cases h
          · exact mem_insert_of_mem (mem_singleton_self _)
          · cases h; exact mem_insert_self _ _
          · cases h
        · rcases mem_insert.1 h with rfl | h
          · rfl
          · rw [mem_singleton.1 h]; trivial
      rw [this]; exact Finset.card_le_two
    let c₁ : V := Sum.inr (Sum.inr (i₁, j₁)); let b₁ : V := Sum.inr (Sum.inl i₁)
    let a₀ : V := Sum.inl false; let b₂ : V := Sum.inr (Sum.inl i₂)
    let c₂ : V := Sum.inr (Sum.inr (i₂, j₂)); have s1 := hvsp c₁ (Sum.inl true) b₁ trivial rfl
    have s2 := hvsp b₁ c₁ a₀ rfl trivial; have s3 := hvsp a₀ b₁ b₂ trivial trivial
    have s4 := hvsp b₂ a₀ c₂ trivial rfl; have s5 := hvsp c₂ b₂ (Sum.inl true) rfl trivial
    have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    have m1 : (m : ℤ) * ((G.degree c₁ : ℤ) - 1) ≤ m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (G.degree c₁ : ℤ) - 1 ≤ 1 by have : G.degree c₁ ≤ 2 := hdc (i₁, j₁); omega) hm0
    have m2 : (m : ℤ) * ((G.degree b₁ : ℤ) - 1) ≤ (m : ℤ) * q := mul_le_mul_of_nonneg_left (by
        have _ : (G.degree b₁ : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast hdb i₁
        omega) hm0
    have m3 : (m : ℤ) * ((G.degree a₀ : ℤ) - 1) ≤ (m : ℤ) * ((p : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by
        have _ : (G.degree a₀ : ℤ) ≤ p := Int.ofNat_le.2 hda; omega) hm0
    have m4 : (m : ℤ) * ((G.degree b₂ : ℤ) - 1) ≤ (m : ℤ) * q := mul_le_mul_of_nonneg_left (by
        have _ : (G.degree b₂ : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast hdb i₂
        omega) hm0
    have m5 : (m : ℤ) * ((G.degree c₂ : ℤ) - 1) ≤ m := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (G.degree c₂ : ℤ) - 1 ≤ 1 by have : G.degree c₂ ≤ 2 := hdc (i₂, j₂); omega) hm0
    have e1 : f s(Sum.inl true, c₁) = f s(c₁, Sum.inl true) := congrArg f Sym2.eq_swap
    have e2 : f s(Sum.inl true, c₂) = f s(c₂, Sum.inl true) := congrArg f Sym2.eq_swap
    have e3 : f s(b₁, c₁) = f s(c₁, b₁) := congrArg f Sym2.eq_swap
    have e4 : f s(a₀, b₁) = f s(b₁, a₀) := congrArg f Sym2.eq_swap
    have e5 : f s(b₂, a₀) = f s(a₀, b₂) := congrArg f Sym2.eq_swap
    have e6 : f s(c₂, b₂) = f s(b₂, c₂) := congrArg f Sym2.eq_swap
    have hlt' : (m : ℤ) * ((p : ℤ) + 2 * q + 1) + 1 < (p : ℤ) * q := by exact_mod_cast hlt_lb
    linarith
  have hle : weakLocalDef G ≤ m := h_78 m q hm hqm
  exact le_antisymm hle hge
open Finset in
private lemma h_48 :
    deficiency (⊤ : SimpleGraph (Fin 3)) = 1 ∧
    localDef (⊤ : SimpleGraph (Fin 3)) = 1 ∧
    weakLocalDef (⊤ : SimpleGraph (Fin 3)) = 1 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  have hnint : ¬ IsIntervalColorable G := by
    rintro ⟨f, hf, hint⟩
    let c01 := f s(0, 1); let c02 := f s(0, 2); let c12 := f s(1, 2)
    have h01_02 : c01 ≠ c02 :=
      (h_02 G f).1 hf 0 1 2 (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    have h01_12 : c01 ≠ c12 := by
      have := (h_02 G f).1 hf 1 0 2 (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
      rwa [show f s(1, 0) = c01 from congrArg f Sym2.eq_swap] at this
    have h02_12 : c02 ≠ c12 := by
      have := (h_02 G f).1 hf 2 0 1 (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
      rwa [show f s(2, 0) = c02
        from congrArg f Sym2.eq_swap, show f s(2, 1) = c12 from congrArg f Sym2.eq_swap] at this
    have hgap : ∀ (v u₁ u₂ : Fin 3), u₁ ≠ v → u₂ ≠ v → u₁ ≠ u₂ →
        |f s(v, u₁) - f s(v, u₂)| = 1 := by
      intro v u₁ u₂ h1 h2 h12; by_contra hne1
      have hne0 : f s(v, u₁) ≠ f s(v, u₂) := (h_02 G f).1 hf v u₁ u₂ h1.symm h2.symm h12
      let mid : ℤ := if f s(v, u₁) < f s(v, u₂) then f s(v, u₁) + 1 else f s(v, u₂) + 1
      have hmid : mid ∈ incidentColors G f v := by
        by_cases hlt : f s(v, u₁) < f s(v, u₂)
        · exact hint v _ ⟨u₁, h1.symm, rfl⟩ _ ⟨u₂, h2.symm, rfl⟩ mid
            (by dsimp [mid]; rw [if_pos hlt]; omega)
            (by dsimp [mid]; rw [if_pos hlt]; rw [abs_of_neg (by omega)] at hne1; omega)
        · exact hint v _ ⟨u₂, h2.symm, rfl⟩ _ ⟨u₁, h1.symm, rfl⟩ mid
            (by dsimp [mid]; rw [if_neg hlt]; omega)
            (by dsimp [mid]; rw [if_neg hlt]; rw [abs_of_pos (by omega)] at hne1; omega)
      rcases hmid with ⟨w, hw, hmw⟩; have : w = u₁ ∨ w = u₂ := by
        have := Fin.val_ne_of_ne (G.ne_of_adj h1); have := Fin.val_ne_of_ne (G.ne_of_adj h2)
        have := Fin.val_ne_of_ne (G.ne_of_adj hw); have := Fin.val_ne_of_ne h12
        by_cases hwu : w = u₁
        · exact Or.inl hwu
        exact Or.inr (Fin.ext (by have := Fin.val_ne_of_ne hwu; omega))
      dsimp only [mid] at hmw; by_cases hc : f s(v, u₁) < f s(v, u₂)
      · rw [if_pos hc] at hmw; rw [abs_of_neg (by omega)] at hne1
        rcases this with rfl | rfl <;> omega
      · rw [if_neg hc] at hmw; rw [abs_of_pos (by omega)] at hne1
        rcases this with rfl | rfl <;> omega
    have g0 := hgap 0 1 2 (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    have g1 := hgap 1 0 2 (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    have g2 := hgap 2 0 1 (by rintro ⟨⟩) (by rintro ⟨⟩) (by rintro ⟨⟩)
    rw [show f s(1, 0) = c01 from congrArg f Sym2.eq_swap] at g1; rw [show f s(2, 0) = c02
      from congrArg f Sym2.eq_swap, show f s(2, 1) = c12 from congrArg f Sym2.eq_swap] at g2
    change |c01 - c02| = 1 at g0; change |c01 - c12| = 1 at g1; change |c02 - c12| = 1 at g2
    rw [abs_eq (by omega)] at g0 g1 g2
    rcases g0 with g0 | g0 <;> rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2 <;> omega
  have hdef_le : deficiency G ≤ 1 := by
    let f : Sym2 (Fin 3) → ℤ := Sym2.lift ⟨fun u v => (u.1 : ℤ) + v.1, fun u v => add_comm ..⟩
    have hf : IsProperEdgeColoring G f := by
      rw [h_02]; intro v u₁ u₂ _ _ hne heq
      exact hne (Fin.ext (by change (v.1 : ℤ) + u₁.1 = v.1 + u₂.1 at heq; omega))
    have h0 : incidentColorFinset G f 0 = {1, 2} := by
      ext z; simp only [h_40, mem_insert, mem_singleton]
      refine ⟨fun ⟨u, hu, he⟩ => by subst he; fin_cases u <;> simp [G, f] at hu ⊢, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨1, by rintro ⟨⟩, rfl⟩
      · exact ⟨2, by rintro ⟨⟩, rfl⟩
    have h1 : incidentColorFinset G f 1 = {1, 3} := by
      ext z; simp only [h_40, mem_insert, mem_singleton]
      refine ⟨fun ⟨u, hu, he⟩ => by subst he; fin_cases u <;> simp [G, f] at hu ⊢, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨0, by rintro ⟨⟩, rfl⟩
      · exact ⟨2, by rintro ⟨⟩, rfl⟩
    have h2 : incidentColorFinset G f 2 = {2, 3} := by
      ext z; simp only [h_40, mem_insert, mem_singleton]
      refine ⟨fun ⟨u, hu, he⟩ => by subst he; fin_cases u <;> simp [G, f] at hu ⊢, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨0, by rintro ⟨⟩, rfl⟩
      · exact ⟨1, by rintro ⟨⟩, rfl⟩
    refine h_46 G hf (le_of_eq ?_)
    rw [Fin.sum_univ_three, h0, h1, h2, h_19 1 2 (by omega),
      h_19 1 3 (by omega), h_19 2 3 (by omega)]; rfl
  have hw_pos : 1 ≤ weakLocalDef G := by
    by_contra h0; exact hnint ((deficiency_hierarchy_and_zero_iff G).2.2.1.1 (by omega))
  have h1 := (deficiency_hierarchy_and_zero_iff G).1
  have h2 := (deficiency_hierarchy_and_zero_iff G).2.1
  dsimp only [G] at *; exact ⟨by omega, by omega, by omega⟩
private lemma h_70 {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) :
    ∃ H : SimpleGraph (Fin (n + 3 * t)), deficiency H = deficiency G + t ∧
      localDef H = max (localDef G) (if t = 0 then 0 else 1) ∧
      weakLocalDef H = max (weakLocalDef G) (if t = 0 then 0 else 1) := by
  induction t with
  | zero => exact ⟨G, by simp, by simp, by simp⟩
  | succ t ih =>
    rcases ih with ⟨H, hd, hl, hw⟩; let H' := graphDisjointUnion H (⊤ : SimpleGraph (Fin 3))
    have htr := disjointUnion_deficiency_triple H (⊤ : SimpleGraph (Fin 3))
    have hk3 := h_48; let eV : (Fin (n + 3 * t) ⊕ Fin 3) ≃ Fin (n + 3 * (t + 1)) :=
      Fintype.equivFinOfCardEq (by simp; omega)
    let H'' := H'.map eV.toEmbedding; have iso : H' ≃g H'' := SimpleGraph.Iso.map eV H'
    rcases iso_inv iso with ⟨id1, id2, id3⟩; refine ⟨H'', ?_, ?_, ?_⟩
    · rw [← id1, htr.1, hd, hk3.1]; omega
    · rw [← id2, htr.2.1, hl, hk3.2.1]; split_ifs <;> simp only [Nat.max_def] <;> split_ifs <;>
      omega
    · rw [← id3, htr.2.2, hw, hk3.2.2]; split_ifs <;> simp only [Nat.max_def] <;> split_ifs <;>
      omega

/-- **Problem 6.2 (infinite families of graphs realizing exact strict triples
`def(G) > def_loc(G) > def_wloc(G) >= 1`)**:
1. (*Connected simple bipartite two-parameter family for every `m >= 1`*) For every `m >= 1` and
   every `q >= max ((2 * m^2 + 3 * m + 1) / 2 + 1) 6`, the connected simple bipartite Hertz graph
   `G = hertzGraph (2 * (m + 1)) q` has `def(G) = D = 2 * m * q - 2 * m - 4`,
   `def_loc(G) = (D + 4) / 5`, and `def_wloc(G) = m`, with `def(G) > def_loc(G) > def_wloc(G)`
   (including `(24, 5, 2)` on `H_{6, 8}`).
2. (*Complete two-parameter cone for `m = 1`*) For every `l >= 2` and every `k >= 3 * l - 2`,
   there exists a finite simple graph `G` with `(def(G), def_loc(G), def_wloc(G)) = (k, l, 1)` and
   `k > l > 1`.
3. (*Unbounded three-parameter cone for every `m >= 1`*) For every `m >= 1`, letting
   `q_0 = (2 * m^2 + 3 * m + 1) / 2 + 1` and `D_0 = 2 * m * q_0 - 2 * m - 4`, for every
   `l >= max (m + 1) ((D_0 + 4) / 5)` and every `k >= D_0 + 3 * l - 2`, there exists a finite
   simple graph `G` with `(def(G), def_loc(G), def_wloc(G)) = (k, l, m)` and `k > l > m >= 1`. -/
theorem problem_6_2_strict_triple_realizations :
    (∀ m q : ℕ, 1 ≤ m → max ((2 * m ^ 2 + 3 * m + 1) / 2 + 1) 6 ≤ q →
      let G := hertzGraph (2 * (m + 1)) q; let D := 2 * m * q - 2 * m - 4
      G.Connected ∧ G.IsBipartite ∧
      deficiency G = D ∧ localDef G = (D + 4) / 5 ∧ weakLocalDef G = m ∧
      m < (D + 4) / 5 ∧ (D + 4) / 5 < D) ∧
    (∀ l k : ℕ, 2 ≤ l → 3 * l - 2 ≤ k → k > l ∧ l > 1 ∧ ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        deficiency G = k ∧ localDef G = l ∧ weakLocalDef G = 1) ∧
    (∀ m : ℕ, 1 ≤ m → let q₀ := (2 * m ^ 2 + 3 * m + 1) / 2 + 1
      let D₀ := 2 * m * q₀ - 2 * m - 4
      ∀ l k : ℕ, max (m + 1) ((D₀ + 4) / 5) ≤ l → D₀ + 3 * l - 2 ≤ k →
        k > l ∧ l > m ∧ ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
          deficiency G = k ∧ localDef G = l ∧ weakLocalDef G = m) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro m q hm hq G D
    have hq1 : (2 * m ^ 2 + 3 * m + 1) / 2 + 1 ≤ q := (le_max_left ..).trans hq
    have hq6 : 6 ≤ q := (le_max_right ..).trans hq
    have hDeq : 2 * (m + 1) * q - 2 * (m + 1) - 2 * q - 2 = D := by
      dsimp [D]; have : 2 * (m + 1) * q = 2 * m * q + 2 * q := by ring
      omega
    have hgt : 2 * (m + 1) + 2 * q + 2 < 2 * (m + 1) * q := by
      have h2 := Nat.mul_le_mul_right q (show 4 ≤ 2 * (m + 1) by omega)
      have h3 := Nat.mul_le_mul_left (2 * (m + 1)) (show 4 ≤ q by omega); omega
    rcases hertz_exact_deficiency_and_localDef (2 * (m + 1)) q (by omega) (by omega) hgt with
      ⟨hc, hb, hd, hl⟩
    rw [hDeq] at hd hl; have hw := hertz_twoFan_exact_weakLocalDef m q hm hq1
    have hml : m < (D + 4) / 5 := by
      by_cases hm1 : m = 1
      · subst hm1; dsimp [D]; omega
      · have h2q : 2 * m ^ 2 + 3 * m + 2 ≤ 2 * q := by omega
        have hDm : 5 * (m + 1) ≤ D + 4 := by
          have hmq : m * (2 * m ^ 2 + 3 * m + 2) ≤ 2 * m * q := by
            refine le_of_le_of_eq (show _ ≤ m * (2 * q) from Nat.mul_le_mul_left m h2q) ?_
            exact by ring
          have hpos : 2 * m + 4 ≤ 2 * m * q := by
            have := Nat.mul_le_mul_left (2 * m) (show 4 ≤ q by omega); omega
          have hcube : 5 * (m + 1) + 2 * m ≤ m * (2 * m ^ 2 + 3 * m + 2) := by
            have e : m * (2 * m ^ 2 + 3 * m + 2) = 2 * m ^ 3 + 3 * m ^ 2 + 2 * m := by ring
            have h3 : 8 ≤ m ^ 3 := le_trans (by omega) (Nat.pow_le_pow_left (by omega : 2 ≤ m) 3)
            have h2 : 2 * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m (by omega)
            omega
          dsimp [D]; omega
        omega
    have hlD : (D + 4) / 5 < D := by
      have : 6 ≤ D := by
        have : 12 * m ≤ 2 * m * q := by
          have := Nat.mul_le_mul_left (2 * m) (show 6 ≤ q by omega); omega
        dsimp [D]; omega
      omega
    exact ⟨hc, hb, hd, hl, hw, hml, hlD⟩
  · intro l k hl hk
    let r := 3 * l + 2; have hmal := malafiejski_exact_deficiency_triple r (by omega)
    let M0 := malafiejskiGraph r; let eM : (Fin 4 ⊕ (Fin 3 × Fin r)) ≃ Fin (4 + 3 * r) :=
      Fintype.equivFinOfCardEq (by simp)
    let M := M0.map eM.toEmbedding; rcases iso_inv (SimpleGraph.Iso.map eM M0) with ⟨id1, id2, id3⟩
    rcases h_70 M (k - (3 * l - 2)) with ⟨G, hd, hl', hw'⟩
    refine ⟨by omega, by omega, _, G, ?_, ?_, ?_⟩
    · rw [hd, show deficiency M = deficiency M0 from id1.symm, hmal.1]; omega
    · rw [hl', show localDef M = localDef M0 from id2.symm, hmal.2.1]; dsimp [r]
      split_ifs <;> simp only [Nat.max_def] <;> split_ifs <;> omega
    · rw [hw', show weakLocalDef M = weakLocalDef M0 from id3.symm, hmal.2.2]
      split_ifs <;> simp only [Nat.max_def] <;> split_ifs <;> omega
  · intro m hm q₀ D₀ l k hl hk; have hq4 : 4 ≤ q₀ := by
      have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm; have : 6 ≤ 2 * m ^ 2 + 3 * m + 1 := by omega
      dsimp [q₀]; omega
    have hgt : 2 * (m + 1) + 2 * q₀ + 2 < 2 * (m + 1) * q₀ := by
      have h2 := Nat.mul_le_mul_right q₀ (show 4 ≤ 2 * (m + 1) by omega)
      have h3 := Nat.mul_le_mul_left (2 * (m + 1)) hq4; omega
    have hDeq : 2 * (m + 1) * q₀ - 2 * (m + 1) - 2 * q₀ - 2 = D₀ := by
      dsimp [D₀]; have : 2 * (m + 1) * q₀ = 2 * m * q₀ + 2 * q₀ := by ring
      omega
    rcases hertz_exact_deficiency_and_localDef (2 * (m + 1)) q₀ (by omega) hq4 hgt with
      ⟨_, _, hdH, hlH⟩
    rw [hDeq] at hdH hlH; have hwH := hertz_twoFan_exact_weakLocalDef m q₀ hm le_rfl
    let r := 3 * l + 2; have hmal := malafiejski_exact_deficiency_triple r (by omega)
    let U0 := graphDisjointUnion (hertzGraph (2 * (m + 1)) q₀) (malafiejskiGraph r)
    have hU := disjointUnion_deficiency_triple (hertzGraph (2 * (m + 1)) q₀) (malafiejskiGraph r)
    let nU := Fintype.card ((Bool ⊕ Fin (2 * (m + 1)) ⊕ (Fin (2 * (m + 1)) × Fin q₀)) ⊕
      (Fin 4 ⊕ (Fin 3 × Fin r)))
    let eU := Fintype.equivFinOfCardEq (n := nU) rfl; let U := U0.map eU.toEmbedding
    rcases iso_inv (SimpleGraph.Iso.map eU U0) with ⟨id1, id2, id3⟩
    rcases h_70 U (k - (D₀ + 3 * l - 2)) with ⟨G, hd, hl', hw'⟩
    have hl1 : m + 1 ≤ l := (le_max_left ..).trans hl
    have hl2 : (D₀ + 4) / 5 ≤ l := (le_max_right ..).trans hl; have hDpos : 2 ≤ D₀ := by
      have : 2 * m * 4 ≤ 2 * m * q₀ := Nat.mul_le_mul_left _ hq4
      have : 2 * m + 6 ≤ 2 * m * q₀ := by omega
      dsimp [D₀]; omega
    have hite (P : Prop) [Decidable P] : (if P then 0 else 1) ≤ m := by
      by_cases hP : P
      · rw [if_pos hP]; exact Nat.zero_le _
      · rw [if_neg hP]; exact hm
    refine ⟨by omega, by omega, _, G, ?_, ?_, ?_⟩
    · have hr4 : r - 4 = 3 * l - 2 := by dsimp only [r]; omega
      have hle2 : 2 ≤ 3 * l := by omega
      have hadd : D₀ + (3 * l - 2) + (k - (D₀ + 3 * l - 2)) = k := by
        rw [← Nat.add_sub_assoc hle2]; exact Nat.add_sub_of_le hk
      rw [hd, show deficiency U = deficiency U0 from id1.symm, hU.1, hdH, hmal.1, hr4, hadd]
    · have hrl : (r - 2) / 3 = l := by dsimp only [r]; omega
      have hml : max (max ((D₀ + 4) / 5) l) (if k - (D₀ + 3 * l - 2) = 0 then 0 else 1) = l := by
        rw [max_eq_right hl2]; exact max_eq_left ((hite _).trans (Nat.le_of_succ_le hl1))
      rw [hl', show localDef U = localDef U0 from id2.symm, hU.2.1, hlH, hmal.2.1, hrl, hml]
    · have hmw : max (max m 1) (if k - (D₀ + 3 * l - 2) = 0 then 0 else 1) = m := by
        rw [max_eq_left hm]; exact max_eq_left (hite _)
      rw [hw', show weakLocalDef U = weakLocalDef U0 from id3.symm, hU.2.2, hwH, hmal.2.2, hmw]

open Finset in
open SimpleGraph in
/-- **Problem 6.3 (subdivided-biclique apex family `K_{a, b}^`)**:
1. For all `a >= 2`, `b >= 2`, `k >= 0`, `K_{a, b}^ = subdividedBicliqueApex a b` is connected,
   simple, and bipartite of order `1 + a + b + a * b` and maximum degree `a * b`, and satisfies
   `k + 1 <= def_wloc(K_{a, b}^)` whenever `(k + 1) * (a + b + 3) + 2 <= a * b`.
2. At `(a, b) = (5, 6)`, `K_{5, 6}^` is a connected simple bipartite graph of order `42` and
   maximum degree `30` (strictly improving `H_{7, 6}` of order `51` and maximum degree `42`) with
   `2 <= def_wloc(K_{5, 6}^)` (no weak near-interval edge coloring).
3. For every `k >= 1`, `K_{2 * k + 3, 2 * k + 4}^` is connected, simple, and bipartite with
   `k + 1 <= def_wloc(K_{2 * k + 3, 2 * k + 4}^)`. -/
theorem problem_6_3_subdividedBicliqueApex :
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ [DecidableRel (subdividedBicliqueApex a b).Adj],
        let G := subdividedBicliqueApex a b
        G.Connected ∧ G.IsBipartite ∧
        Fintype.card (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin a × Fin b)) = 1 + a + b + a * b ∧
        G.maxDegree = a * b ∧
        ∀ k : ℕ, (k + 1) * (a + b + 3) + 2 ≤ a * b → k + 1 ≤ weakLocalDef G) ∧
    (∀ [DecidableRel (subdividedBicliqueApex 5 6).Adj],
      (subdividedBicliqueApex 5 6).Connected ∧ (subdividedBicliqueApex 5 6).IsBipartite ∧
      Fintype.card (Unit ⊕ Fin 5 ⊕ Fin 6 ⊕ (Fin 5 × Fin 6)) = 42 ∧
      (subdividedBicliqueApex 5 6).maxDegree = 30 ∧
      2 ≤ weakLocalDef (subdividedBicliqueApex 5 6)) ∧
    (∀ k : ℕ, 1 ≤ k → k + 1 ≤ weakLocalDef (subdividedBicliqueApex (2 * k + 3) (2 * k + 4))) := by
  have hgen : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ [DecidableRel (subdividedBicliqueApex a b).Adj],
        let G := subdividedBicliqueApex a b
        G.Connected ∧ G.IsBipartite ∧
        Fintype.card (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin a × Fin b)) = 1 + a + b + a * b ∧
        G.maxDegree = a * b ∧
        ∀ k : ℕ, (k + 1) * (a + b + 3) + 2 ≤ a * b → k + 1 ≤ weakLocalDef G := by
    intro a b ha hb _ G
    classical
    let V := Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin a × Fin b); have hconn : G.Connected := by
      have to0 : ∀ x : V, G.Reachable (Sum.inl ()) x := by
        rintro (⟨⟩ | (i | (j | ij)))
        · exact Reachable.refl _
        · exact (Adj.reachable
            (v := Sum.inr (Sum.inr (Sum.inr (i, ⟨0, by omega⟩)))) trivial).trans
            (Adj.reachable rfl)
        · exact (Adj.reachable
            (v := Sum.inr (Sum.inr (Sum.inr (⟨0, by omega⟩, j)))) trivial).trans
            (Adj.reachable rfl)
        · exact Adj.reachable trivial
      exact Connected.mk fun x y => (to0 x).symm.trans (to0 y)
    have hbip : G.IsBipartite := ⟨SimpleGraph.Coloring.mk
        (fun x => match x with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr (Sum.inl _)) => 0
          | Sum.inr (Sum.inr (Sum.inr _)) => 1)
        (fun {x y} h => by
          rcases x with ⟨⟩ | (i | (j | ij)) <;> rcases y with ⟨⟩ | (i' | (j' | ij')) <;>
            simp [G, subdividedBicliqueApex] at h ⊢)⟩
    have hcard : Fintype.card V = 1 + a + b + a * b := by simp [V]; ring
    have hd0 : G.degree (Sum.inl ()) = a * b := by
      rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inl ()) = univ.image
          (fun ij : Fin a × Fin b => (Sum.inr (Sum.inr (Sum.inr ij)) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; trivial⟩
        rcases x with ⟨⟩ | (_ | (_ | v))
        exacts [h.elim, h.elim, h.elim, mem_image_of_mem _ (mem_univ v)]
      rw [this, card_image_of_injective _
        (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))]; simp
    have hdL : ∀ i : Fin a, G.degree (Sum.inr (Sum.inl i)) = b := fun i => by
      rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inr (Sum.inl i)) = univ.image
          (fun j : Fin b => (Sum.inr (Sum.inr (Sum.inr (i, j))) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; rfl⟩
        rcases x with ⟨⟩ | (_ | (_ | ⟨_, j⟩))
        exacts [h.elim, h.elim, h.elim, h ▸ mem_image_of_mem _ (mem_univ j)]
      rw [this, card_image_of_injective _
        (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))).2), card_fin]
    have hdR : ∀ j : Fin b, G.degree (Sum.inr (Sum.inr (Sum.inl j))) = a := fun j => by
      rw [← card_neighborFinset_eq_degree]
      have : G.neighborFinset (Sum.inr (Sum.inr (Sum.inl j))) = univ.image
          (fun i : Fin a => (Sum.inr (Sum.inr (Sum.inr (i, j))) : V)) := by
        ext x; rw [G.mem_neighborFinset]
        refine ⟨fun h => ?_, fun h => by rcases mem_image.1 h with ⟨_, _, rfl⟩; rfl⟩
        rcases x with ⟨⟩ | (_ | (_ | ⟨i, _⟩))
        exacts [h.elim, h.elim, h.elim, h ▸ mem_image_of_mem _ (mem_univ i)]
      rw [this, card_image_of_injective _
        (fun _ _ h => (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))).1), card_fin]
    have hdM : ∀ ij : Fin a × Fin b, G.degree (Sum.inr (Sum.inr (Sum.inr ij))) = 3 :=
      fun ⟨i, j⟩ => by
        rw [← card_neighborFinset_eq_degree]
        have : G.neighborFinset (Sum.inr (Sum.inr (Sum.inr (i, j)))) =
            {Sum.inl (), Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j))} := by
          ext x; rw [G.mem_neighborFinset]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases x with ⟨⟩ | (_ | (_ | _))
            · exact mem_insert_self _ _
            · cases h; exact mem_insert_of_mem (mem_insert_self _ _)
            · cases h; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
            · cases h
          · simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl | rfl; exacts [trivial, rfl, rfl]
        rw [this, card_insert_of_notMem (fun h => by
            exact (mem_insert.1 h).elim (fun g => nomatch g) (fun g => nomatch mem_singleton.1 g)),
          card_pair (by rintro ⟨⟩)]
    have hmax : G.maxDegree = a * b := le_antisymm
      (maxDegree_le_of_forall_degree_le G (a * b) fun x => by
        rcases x with ⟨⟩ | (i | (j | ij))
        · exact hd0.le
        · rw [hdL i]; exact le_trans (by omega) (Nat.mul_le_mul_right b (by omega : 1 ≤ a))
        · rw [hdR j]; exact le_trans (by omega) (Nat.mul_le_mul_left a (by omega : 1 ≤ b))
        · rw [hdM ij]
          exact le_trans (by omega) (Nat.mul_le_mul (by omega : 2 ≤ a) (by omega : 2 ≤ b)))
      (hd0 ▸ G.degree_le_maxDegree (Sum.inl ()))
    refine ⟨hconn, hbip, hcard, hmax, fun k hk => ?_⟩
    by_contra hlt; rcases h_10 G with ⟨f, hf, hfw⟩
    have hfw' : ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) k :=
      fun v c₁ hc₁ c₂ hc₂ x h1 h2 => by
        rcases hfw v c₁ hc₁ c₂ hc₂ x h1 (by omega) with ⟨c, hc, g1, g2⟩; exact ⟨c, hc, g1, by omega⟩
    let S0 := incidentColorFinset G f (Sum.inl ())
    have hS0c : S0.card = a * b := by rw [card_icf G hf, hd0]
    have hne : S0.Nonempty := card_pos.1 (by rw [hS0c]; exact Nat.mul_pos (by omega) (by omega))
    rcases (h_40 G f (Sum.inl ()) _).1 (S0.min'_mem hne) with ⟨x₁, hx₁, hmin⟩
    rcases (h_40 G f (Sum.inl ()) _).1 (S0.max'_mem hne) with
      ⟨x₂, hx₂, hmax'⟩
    let mkM : Fin a × Fin b → V := fun ij => Sum.inr (Sum.inr (Sum.inr ij))
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ : ∃ ij, x₁ = mkM ij := by
      rcases x₁ with ⟨⟩ | (_ | (_ | ij)) <;> cases hx₁; exact ⟨ij, rfl⟩
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ : ∃ ij, x₂ = mkM ij := by
      rcases x₂ with ⟨⟩ | (_ | (_ | ij)) <;> cases hx₂; exact ⟨ij, rfl⟩
    have hgap : (a * b : ℤ) - 1 ≤ f s(Sum.inl (), mkM (i₂, j₂)) -
        f s(Sum.inl (), mkM (i₁, j₁)) := by
      rw [hmin, hmax']
      have hc := card_le_card (show S0 ⊆ Finset.Icc (S0.min' hne) (S0.max' hne) from
        fun c hc => mem_Icc.2 ⟨S0.min'_le c hc, S0.le_max' c hc⟩)
      rw [Int.card_Icc, hS0c] at hc; have := S0.min'_le _ (S0.max'_mem hne); omega
    have hvsp : ∀ v u w, G.Adj v u → G.Adj v w →
        f s(v, w) - f s(v, u) ≤ ((k : ℤ) + 1) * ((G.degree v : ℤ) - 1) := by
      intro v u w hu hw
      have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
        ext c; exact h_40 G f v c
      have hs := h_07 (hset.symm ▸ hfw' v)
        ((h_40 G f v _).2 ⟨u, hu, rfl⟩)
        ((h_40 G f v _).2 ⟨w, hw, rfl⟩)
      rwa [card_icf G hf v] at hs
    have hmin_step : f s(mkM (i₁, j₁), Sum.inr (Sum.inl i₁)) -
        f s(mkM (i₁, j₁), Sum.inl ()) ≤ (k : ℤ) + 1 ∨
        f s(mkM (i₁, j₁), Sum.inr (Sum.inr (Sum.inl j₁))) -
        f s(mkM (i₁, j₁), Sum.inl ()) ≤ (k : ℤ) + 1 := by
      let c0 := f s(mkM (i₁, j₁), Sum.inl ()); let cL := f s(mkM (i₁, j₁), Sum.inr (Sum.inl i₁))
      let cR := f s(mkM (i₁, j₁), Sum.inr (Sum.inr (Sum.inl j₁))); by_contra hboth
      rcases hfw' (mkM (i₁, j₁)) c0 ⟨Sum.inl (), trivial, rfl⟩ cL
        ⟨Sum.inr (Sum.inl i₁), rfl, rfl⟩ (c0 + 1) (by omega) (by omega) with
        ⟨c, ⟨w, hw, rfl⟩, h1, h2⟩
      rcases w with ⟨⟩ | (i' | (j' | _))
      · change c0 + 1 ≤ c0 at h1; omega
      · cases (show i' = i₁ from hw); change cL ≤ c0 + 1 + k at h2; omega
      · cases (show j' = j₁ from hw); change cR ≤ c0 + 1 + k at h2; omega
      · exact hw.elim
    have hk' : ((k : ℤ) + 1) * ((a : ℤ) + b + 3) + 2 ≤ (a : ℤ) * b := by exact_mod_cast hk
    rcases hmin_step with s1 | s1
    · have s2 := hvsp (Sum.inr (Sum.inl i₁)) (mkM (i₁, j₁)) (mkM (i₁, j₂)) rfl rfl
      have s3 := hvsp (mkM (i₁, j₂)) (Sum.inr (Sum.inl i₁)) (Sum.inr (Sum.inr (Sum.inl j₂))) rfl rfl
      have s4 := hvsp (Sum.inr (Sum.inr (Sum.inl j₂))) (mkM (i₁, j₂)) (mkM (i₂, j₂)) rfl rfl
      have s5 := hvsp (mkM (i₂, j₂)) (Sum.inr (Sum.inr (Sum.inl j₂))) (Sum.inl ()) rfl trivial
      rw [hdL] at s2; rw [hdM] at s3 s5; rw [hdR] at s4
      have e1 : f s(Sum.inr (Sum.inl i₁), mkM (i₁, j₁)) =
          f s(mkM (i₁, j₁), Sum.inr (Sum.inl i₁)) := congrArg f Sym2.eq_swap
      have e2 : f s(Sum.inr (Sum.inl i₁), mkM (i₁, j₂)) =
          f s(mkM (i₁, j₂), Sum.inr (Sum.inl i₁)) := congrArg f Sym2.eq_swap
      have e3 : f s(Sum.inr (Sum.inr (Sum.inl j₂)), mkM (i₁, j₂)) =
          f s(mkM (i₁, j₂), Sum.inr (Sum.inr (Sum.inl j₂))) := congrArg f Sym2.eq_swap
      have e4 : f s(Sum.inr (Sum.inr (Sum.inl j₂)), mkM (i₂, j₂)) =
          f s(mkM (i₂, j₂), Sum.inr (Sum.inr (Sum.inl j₂))) := congrArg f Sym2.eq_swap
      have e0 : f s(Sum.inl (), mkM (i₁, j₁)) = f s(mkM (i₁, j₁), Sum.inl ()) :=
        congrArg f Sym2.eq_swap
      have e5 : f s(Sum.inl (), mkM (i₂, j₂)) = f s(mkM (i₂, j₂), Sum.inl ()) :=
        congrArg f Sym2.eq_swap
      push_cast at s1 s2 s3 s4 s5 hgap; linarith
    · have s2 := hvsp (Sum.inr (Sum.inr (Sum.inl j₁))) (mkM (i₁, j₁)) (mkM (i₂, j₁)) rfl rfl
      have s3 := hvsp (mkM (i₂, j₁)) (Sum.inr (Sum.inr (Sum.inl j₁))) (Sum.inr (Sum.inl i₂)) rfl rfl
      have s4 := hvsp (Sum.inr (Sum.inl i₂)) (mkM (i₂, j₁)) (mkM (i₂, j₂)) rfl rfl
      have s5 := hvsp (mkM (i₂, j₂)) (Sum.inr (Sum.inl i₂)) (Sum.inl ()) rfl trivial
      rw [hdR] at s2; rw [hdM] at s3 s5; rw [hdL] at s4
      have e1 : f s(Sum.inr (Sum.inr (Sum.inl j₁)), mkM (i₁, j₁)) =
          f s(mkM (i₁, j₁), Sum.inr (Sum.inr (Sum.inl j₁))) := congrArg f Sym2.eq_swap
      have e2 : f s(Sum.inr (Sum.inr (Sum.inl j₁)), mkM (i₂, j₁)) =
          f s(mkM (i₂, j₁), Sum.inr (Sum.inr (Sum.inl j₁))) := congrArg f Sym2.eq_swap
      have e3 : f s(Sum.inr (Sum.inl i₂), mkM (i₂, j₁)) =
          f s(mkM (i₂, j₁), Sum.inr (Sum.inl i₂)) := congrArg f Sym2.eq_swap
      have e4 : f s(Sum.inr (Sum.inl i₂), mkM (i₂, j₂)) =
          f s(mkM (i₂, j₂), Sum.inr (Sum.inl i₂)) := congrArg f Sym2.eq_swap
      have e0 : f s(Sum.inl (), mkM (i₁, j₁)) = f s(mkM (i₁, j₁), Sum.inl ()) :=
        congrArg f Sym2.eq_swap
      have e5 : f s(Sum.inl (), mkM (i₂, j₂)) = f s(mkM (i₂, j₂), Sum.inl ()) :=
        congrArg f Sym2.eq_swap
      push_cast at s1 s2 s3 s4 s5 hgap; linarith
  refine ⟨hgen, fun [_] => ?_, fun k hk => ?_⟩
  · rcases hgen 5 6 (by omega) (by omega) with ⟨hc, hb, hcard, hmax, hlb⟩
    exact ⟨hc, hb, hcard, hmax, hlb 1 (by omega)⟩
  · classical
    exact (hgen (2 * k + 3) (2 * k + 4) (by omega) (by omega)).2.2.2.2 k (le_of_eq (by ring))
private def h_04 (d₁ d₂ : Duad6) (hd : Disjoint d₁.1 d₂.1) :
    Syntheme6 := by
  let d₃ : Finset (Fin 6) := (d₁.1 ∪ d₂.1)ᶜ
  have hc12 : (d₁.1 ∪ d₂.1).card = 4 := by
    rw [Finset.card_union_of_disjoint hd, d₁.2, d₂.2]
  have hc3 : d₃.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hc12]
  have hd13 : Disjoint d₁.1 d₃ := Finset.disjoint_left.2 fun x h1 h3 =>
    Finset.mem_compl.1 h3 (Finset.mem_union_left _ h1)
  have hd23 : Disjoint d₂.1 d₃ := Finset.disjoint_left.2 fun x h2 h3 =>
    Finset.mem_compl.1 h3 (Finset.mem_union_right _ h2)
  have hne : ∀ {a b : Finset (Fin 6)}, a.card = 2 → Disjoint a b → a ≠ b := fun {a b} hc h he => by
      rcases Finset.card_pos.1 (by omega : 0 < a.card) with ⟨x, hx⟩
      exact Finset.disjoint_left.1 h hx (he ▸ hx)
  refine ⟨{d₁.1, d₂.1, d₃}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne d₁.2 hd, hne d₁.2 hd13]),
      Finset.card_pair (hne d₂.2 hd23)]
  · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl; exacts [d₁.2, d₂.2, hc3]
  · intro s hs t ht hst; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact (hst rfl).elim | exact hd | exact hd.symm | exact hd13 | exact hd13.symm |
        exact hd23 | exact hd23.symm
open Finset in
private lemma h_60 [Fintype Syntheme6] :
    Fintype.card Duad6 = 15 ∧ Fintype.card Syntheme6 = 15 ∧
    (∀ d : Duad6, (Finset.univ.filter fun P : Syntheme6 => d.1 ∈ P.1).card = 3) := by
  classical
  have hduad : Fintype.card Duad6 = 15 := by
    rw [Fintype.card_subtype]; have : (Finset.univ.filter fun s : Finset (Fin 6) => s.card = 2) =
        (Finset.univ : Finset (Fin 6)).powersetCard 2 := by
      ext s; simp [mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_fin]; rfl
  have hper_d : ∀ d : Duad6, (Finset.univ.filter fun P : Syntheme6 => d.1 ∈ P.1).card = 3 := by
    intro d; let rem : Finset (Fin 6) := d.1ᶜ
    have hrc : rem.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, d.2]
    rcases card_pos.1 (by omega : 0 < rem.card) with ⟨x₀, hx₀⟩
    let others : Finset (Fin 6) := rem.erase x₀
    have hoc : others.card = 3 := by rw [card_erase_of_mem hx₀, hrc]
    let hmk : ∀ y ∈ others, Syntheme6 := fun y hy =>
      have hne : x₀ ≠ y := fun h => (mem_erase.1 hy).1 h.symm
      let d₂ : Duad6 := ⟨{x₀, y}, card_pair hne⟩
      have hdisj : Disjoint d.1 d₂.1 := disjoint_left.2 fun z hzd hz2 => by
        simp only [d₂, mem_insert, mem_singleton] at hz2; rcases hz2 with rfl | rfl
        · exact mem_compl.1 hx₀ hzd
        · exact mem_compl.1 (mem_erase.1 hy).2 hzd
      h_04 d d₂ hdisj
    refine Eq.trans (Finset.card_bij (fun y hy => hmk y hy)
      (fun y hy => mem_filter.2
        ⟨mem_univ _, by simp [hmk, h_04]⟩)
      (fun y₁ hy₁ y₂ hy₂ he => ?_)
      (fun P hP => ?_)).symm hoc
    · have hmem : ({x₀, y₁} : Finset (Fin 6)) ∈ (hmk y₂ hy₂).1 := by
        rw [← he]; simp [hmk, h_04]
      simp only [hmk, h_04, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2 | h3
      · exact (mem_compl.1 hx₀ (h1 ▸ by simp)).elim
      · have : y₁ ∈ ({x₀, y₂} : Finset (Fin 6)) := h2 ▸ by simp
        simp only [mem_insert, mem_singleton] at this
        exact this.resolve_left (mem_erase.1 hy₁).1
      · have : x₀ ∈ (d.1 ∪ {x₀, y₂})ᶜ := h3 ▸ by simp
        simp at this
    · have hdP : d.1 ∈ P.1 := (mem_filter.1 hP).2
      have hunion : P.1.biUnion id = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_biUnion (t := id) (fun s hs t ht hst => P.2.2.2 s hs t ht hst)]
        calc ∑ s ∈ P.1, s.card = ∑ _ ∈ P.1, 2 := sum_congr rfl fun s hs => P.2.2.1 s hs
          _ = P.1.card * 2 := by rw [sum_const, smul_eq_mul]
          _ = 6 := by rw [P.2.1]
          _ = Fintype.card (Fin 6) := (Fintype.card_fin 6).symm)
      rcases Finset.mem_biUnion.1 (hunion ▸ mem_univ x₀) with ⟨s, hsP, hxs⟩
      have hsd : s ≠ d.1 := fun h => mem_compl.1 hx₀ (h ▸ hxs); have hxs' : x₀ ∈ s := hxs
      have hsc : (s.erase x₀).card = 1 := by
        rw [card_erase_of_mem hxs', P.2.2.1 s hsP]
      rcases Finset.card_eq_one.1 hsc with ⟨y, hy⟩
      have hym : y ∈ s.erase x₀ := hy ▸ mem_singleton_self y
      have hys : y ∈ s := Finset.mem_of_mem_erase hym
      have hyx : y ≠ x₀ := (mem_erase.1 hym).1; have hs_eq : s = {x₀, y} := by
        ext z; by_cases hzx : z = x₀
        · cases hzx; simp [hxs']
        · have : z ∈ s ↔ z ∈ s.erase x₀ := ⟨fun h => mem_erase.2 ⟨hzx, h⟩,
            Finset.mem_of_mem_erase⟩
          rw [this, hy]; simp [hzx]
      have hyo : y ∈ others := mem_erase.2 ⟨hyx, mem_compl.2 fun hyd =>
        disjoint_left.1 (P.2.2.2 s hsP d.1 hdP hsd) hys hyd⟩
      refine ⟨y, hyo, Subtype.ext (Finset.eq_of_subset_of_card_le (fun t ht => ?_)
        (by rw [P.2.1, (hmk y hyo).2.1]))⟩
      simp only [hmk, h_04, mem_insert, mem_singleton] at ht
      rcases ht with rfl | h2 | h3
      · exact hdP
      · exact h2 ▸ hs_eq ▸ hsP
      · have hc1 : ((P.1.erase d.1).erase s).card = 1 := by
          rw [card_erase_of_mem (mem_erase.2 ⟨hsd, hsP⟩), card_erase_of_mem hdP, P.2.1]
        rcases Finset.card_eq_one.1 hc1 with ⟨r, hr⟩
        have hrm : r ∈ (P.1.erase d.1).erase s := hr ▸ mem_singleton_self r
        have hrP : r ∈ P.1 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrm)
        have hre : t = r := Finset.eq_of_subset_of_card_le (fun z hz => by
          rw [h3] at hz; rcases Finset.mem_biUnion.1 (hunion ▸ mem_univ z) with ⟨q, hqP, hzq⟩
          have hqd : q ≠ d.1 := fun e => mem_compl.1 hz (mem_union_left _ (e ▸ hzq))
          have hqs : q ≠ s := fun e =>
            mem_compl.1 hz (mem_union_right _ (hs_eq ▸ e ▸ hzq))
          have hqr : q = r := mem_singleton.1
            (hr ▸ mem_erase.2 ⟨hqs, mem_erase.2 ⟨hqd, hqP⟩⟩)
          exact hqr ▸ hzq) (by
          rw [P.2.2.1 r hrP, h3, ← hs_eq, Finset.card_compl, Fintype.card_fin,
            card_union_of_disjoint (P.2.2.2 d.1 hdP s hsP hsd.symm), d.2, P.2.2.1 s hsP])
        exact hre ▸ hrP
  have hsyn : Fintype.card Syntheme6 = 15 := by
    have hdbl : ∑ d : Duad6, (Finset.univ.filter fun P : Syntheme6 => d.1 ∈ P.1).card =
        ∑ P : Syntheme6, (Finset.univ.filter fun d : Duad6 => d.1 ∈ P.1).card := by
      simp_rw [card_filter]; exact Finset.sum_comm
    have hlhs : ∑ d : Duad6, (Finset.univ.filter fun P : Syntheme6 => d.1 ∈ P.1).card = 45 := by
      simp [hper_d, hduad]
    have hrhs : ∀ P : Syntheme6, (Finset.univ.filter fun d : Duad6 => d.1 ∈ P.1).card = 3 := by
      intro P; exact (Finset.card_bij (fun d _ => d.1) (fun d hd => (mem_filter.1 hd).2)
        (fun _ _ _ _ => Subtype.ext)
        (fun s hs => ⟨⟨s, P.2.2.1 s hs⟩, mem_filter.2 ⟨mem_univ _, hs⟩, rfl⟩)).trans P.2.1
    simp only [hrhs, sum_const, card_univ, smul_eq_mul] at hdbl; omega
  exact ⟨hduad, hsyn, hper_d⟩

open Finset in
open SimpleGraph in
/-- **Problem 6.3 (partial-apex Tutte-Coxeter `GQ(2, 2)` graph of order `31` and maximum degree
`28`)**: `tutteCoxeterPartialApex` is a connected simple graph on `31` vertices with maximum
degree `28` (cutting maximum degree from `42` to `28` and order from `51` to `31` relative to
`H_{7, 6}`) and `2 <= def_wloc(tutteCoxeterPartialApex)` (no weak near-interval edge coloring). -/
theorem problem_6_3_tutteCoxeterPartialApex [Fintype Syntheme6]
    [DecidableRel tutteCoxeterPartialApex.Adj] :
    tutteCoxeterPartialApex.Connected ∧
    Fintype.card (Unit ⊕ Duad6 ⊕ Syntheme6) = 31 ∧
    tutteCoxeterPartialApex.maxDegree = 28 ∧
    2 ≤ weakLocalDef tutteCoxeterPartialApex := by
  classical
  let G := tutteCoxeterPartialApex
  let V := Unit ⊕ Duad6 ⊕ Syntheme6
  rcases h_60 with ⟨hcD, hcS, hperD⟩
  have hcard : Fintype.card V = 31 := by simp [V, hcD, hcS]
  have hgq : ∀ (d : Duad6) (P : Syntheme6),
      d.1 ∈ P.1 ∨ ∃ (Q : Syntheme6) (s : Duad6), d.1 ∈ Q.1 ∧ s.1 ∈ Q.1 ∧ s.1 ∈ P.1 := by
    intro d P; by_cases hd : d.1 ∈ P.1
    · exact Or.inl hd
    · right; have hex_disj : ∃ s ∈ P.1, Disjoint d.1 s := by
        by_contra hno; have hhit : ∀ s ∈ P.1, 1 ≤ (s ∩ d.1).card := fun s hs => card_pos.2 (by
          by_contra hemp
          exact hno ⟨s, hs, Finset.disjoint_iff_inter_eq_empty.2
            (by rw [Finset.inter_comm]; exact Finset.not_nonempty_iff_eq_empty.1 hemp)⟩)
        have hle : (P.1.biUnion fun s => s ∩ d.1).card ≤ d.1.card :=
          card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_right)
        rw [Finset.card_biUnion (fun s hs t ht hst => disjoint_left.2 fun x h1 h2 =>
          disjoint_left.1 (P.2.2.2 s hs t ht hst)
            (mem_inter.1 h1).1 (mem_inter.1 h2).1), d.2] at hle
        have h3 : 3 ≤ ∑ s ∈ P.1, (s ∩ d.1).card := by
          calc 3 = ∑ _ ∈ P.1, 1 := by simp [P.2.1]
            _ ≤ ∑ s ∈ P.1, (s ∩ d.1).card := sum_le_sum hhit
        omega
      rcases hex_disj with ⟨s, hsP, hdisj⟩; let sD : Duad6 := ⟨s, P.2.2.1 s hsP⟩
      let Q := h_04 d sD hdisj
      exact ⟨Q, sD, by simp [Q, h_04],
        by simp [Q, h_04, sD], hsP⟩
  have hconn : G.Connected := by
    have to0 : ∀ x : V, G.Reachable (Sum.inl ()) x := by
      rintro (⟨⟩ | (d | P))
      · exact Reachable.refl _
      · rcases card_pos.1 (by rw [hperD d]; omega) with ⟨P, hP⟩
        have hdP : G.Adj (Sum.inr (Sum.inr P)) (Sum.inr (Sum.inl d)) := (mem_filter.1 hP).2
        exact (Adj.reachable (v := Sum.inr (Sum.inr P)) trivial).trans hdP.reachable
      · exact Adj.reachable trivial
    exact Connected.mk fun x y => (to0 x).symm.trans (to0 y)
  let d01 : Duad6 := ⟨{0, 1}, card_pair (by rintro ⟨⟩)⟩
  let d02 : Duad6 := ⟨{0, 2}, card_pair (by rintro ⟨⟩)⟩
  have hd01_ne : d01 ≠ d02 := fun h => by
    have hm : (1 : Fin 6) ∈ ({0, 2} : Finset (Fin 6)) := by
      change (1 : Fin 6) ∈ d02.1; rw [← h]; simp [d01]
    simp at hm
  have hd0 : G.degree (Sum.inl ()) = 28 := by
    rw [← card_neighborFinset_eq_degree]
    let Dgood : Finset Duad6 := (univ.erase d01).erase d02; have hDgc : Dgood.card = 13 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hd01_ne.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, hcD]
    have heq : G.neighborFinset (Sum.inl ()) = (Dgood.image fun d => (Sum.inr (Sum.inl d) : V)) ∪
        (univ.image fun P : Syntheme6 => (Sum.inr (Sum.inr P) : V)) := by
      ext x; rcases x with ⟨⟩ | (d | P)
      · refine ⟨fun h => ((G.mem_neighborFinset ..).1 h).elim, fun h => ?_⟩
        rcases mem_union.1 h with h | h <;> rcases mem_image.1 h with ⟨_, _, h⟩ <;> nomatch h
      · rw [G.mem_neighborFinset]
        simp only [G, tutteCoxeterPartialApex, mem_union, mem_image, mem_erase, mem_univ,
          and_true, Dgood, Subtype.ext_iff, d01, d02, Sum.inr.injEq, Sum.inl.injEq,
          reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun ⟨h1, h2⟩ => ⟨d, ⟨Subtype.ext_iff.not.2 h2, Subtype.ext_iff.not.2 h1⟩, rfl⟩,
          fun ⟨_, ⟨h2, h1⟩, he⟩ => by
            cases Subtype.ext he; exact ⟨Subtype.ext_iff.not.1 h1, Subtype.ext_iff.not.1 h2⟩⟩
      · exact ⟨fun _ => mem_union_right _ (mem_image_of_mem _ (mem_univ P)),
          fun _ => (G.mem_neighborFinset ..).2 trivial⟩
    rw [heq, card_union_of_disjoint (disjoint_left.2 fun x h1 h2 => by
        rcases mem_image.1 h1 with ⟨_, _, rfl⟩; rcases mem_image.1 h2 with ⟨_, _, h⟩; nomatch h),
      card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
      card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
      hDgc, card_univ, hcS]
  have hdD : ∀ d : Duad6, G.degree (Sum.inr (Sum.inl d)) ≤ 4 := fun d => by
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (Sum.inr (Sum.inl d)) ⊆
        insert (Sum.inl ()) ((univ.filter fun P : Syntheme6 => d.1 ∈ P.1).image
          fun P => (Sum.inr (Sum.inr P) : V)) := by
      intro x hx; rw [G.mem_neighborFinset] at hx; rcases x with ⟨⟩ | (_ | P)
      · exact mem_insert_self _ _
      · exact hx.elim
      · exact mem_insert_of_mem (mem_image.2 ⟨P, mem_filter.2 ⟨mem_univ P, hx⟩, rfl⟩)
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    rw [card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)), hperD d]
  have hdS : ∀ P : Syntheme6, G.degree (Sum.inr (Sum.inr P)) = 4 := fun P => by
    rw [← card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (Sum.inr (Sum.inr P)) =
        insert (Sum.inl ()) ((univ.filter fun d : Duad6 => d.1 ∈ P.1).image
          fun d => (Sum.inr (Sum.inl d) : V)) := by
      ext x; rw [G.mem_neighborFinset]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases x with ⟨⟩ | (d | _)
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.2 ⟨d, mem_filter.2 ⟨mem_univ d, h⟩, rfl⟩)
        · cases h
      · rcases mem_insert.1 h with rfl | h
        · trivial
        · rcases mem_image.1 h with ⟨d, hd, rfl⟩; exact (mem_filter.1 hd).2
    have h3 : (univ.filter fun d : Duad6 => d.1 ∈ P.1).card = 3 := by
      exact (card_bij (fun d _ => d.1) (fun d hd => (mem_filter.1 hd).2)
        (fun _ _ _ _ => Subtype.ext)
        (fun s hs => ⟨⟨s, P.2.2.1 s hs⟩, mem_filter.2 ⟨mem_univ _, hs⟩, rfl⟩)).trans P.2.1
    rw [heq, card_insert_of_notMem (by
        rintro h; rcases mem_image.1 h with ⟨_, _, h⟩; nomatch h),
      card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)), h3]
  have hmax : G.maxDegree = 28 := le_antisymm
    (maxDegree_le_of_forall_degree_le G 28 fun x => by
      rcases x with ⟨⟩ | (d | P)
      · exact hd0.le
      · exact (hdD d).trans (by omega)
      · rw [hdS P]; omega)
    (hd0 ▸ G.degree_le_maxDegree (Sum.inl ()))
  have hwloc : 2 ≤ weakLocalDef G := by
    by_contra hlt; rcases h_10 G with ⟨f, hf, hfw⟩
    have hfw1 : ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) 1 := fun v a ha b hb x h1 h2 => by
        rcases hfw v a ha b hb x h1 (by omega) with ⟨c, hc, g1, g2⟩; exact ⟨c, hc, g1, by omega⟩
    have hvsp6 : ∀ (v u w : V), v ≠ Sum.inl () → G.Adj v u → G.Adj v w →
        f s(v, w) - f s(v, u) ≤ 6 := by
      intro v u w hvn hu hw
      have hset : (incidentColorFinset G f v : Set ℤ) = incidentColors G f v := by
        ext c; exact h_40 G f v c
      have hs := h_07 (hset.symm ▸ hfw1 v)
        ((h_40 G f v _).2 ⟨u, hu, rfl⟩)
        ((h_40 G f v _).2 ⟨w, hw, rfl⟩)
      rw [card_icf G hf v] at hs; have hdv : G.degree v ≤ 4 := by
        rcases v with ⟨⟩ | (d | P)
        · exact (hvn rfl).elim
        · exact hdD d
        · exact (hdS P).le
      omega
    have hopp_DP : ∀ (d : Duad6) (P : Syntheme6) (u w : V),
        G.Adj (Sum.inr (Sum.inl d)) u → G.Adj (Sum.inr (Sum.inr P)) w →
        f s(Sum.inr (Sum.inr P), w) - f s(Sum.inr (Sum.inl d), u) ≤ 24 := by
      intro d P u w hu hw; rcases hgq d P with hdP | ⟨Q, s, hdQ, hsQ, hsP⟩
      · have s1 := hvsp6 (Sum.inr (Sum.inl d)) u (Sum.inr (Sum.inr P)) (by rintro ⟨⟩) hu hdP
        have s2 := hvsp6 (Sum.inr (Sum.inr P)) (Sum.inr (Sum.inl d)) w (by rintro ⟨⟩) hdP hw
        have e1 : f s(Sum.inr (Sum.inr P), Sum.inr (Sum.inl d)) =
            f s(Sum.inr (Sum.inl d), Sum.inr (Sum.inr P)) := congrArg f Sym2.eq_swap
        omega
      · have s1 := hvsp6 (Sum.inr (Sum.inl d)) u (Sum.inr (Sum.inr Q)) (by rintro ⟨⟩) hu hdQ
        have s2 := hvsp6 (Sum.inr (Sum.inr Q)) (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inl s))
          (by rintro ⟨⟩) hdQ hsQ
        have s3 := hvsp6 (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr Q)) (Sum.inr (Sum.inr P))
          (by rintro ⟨⟩) hsQ hsP
        have s4 := hvsp6 (Sum.inr (Sum.inr P)) (Sum.inr (Sum.inl s)) w (by rintro ⟨⟩) hsP hw
        have e1 : f s(Sum.inr (Sum.inr Q), Sum.inr (Sum.inl d)) =
            f s(Sum.inr (Sum.inl d), Sum.inr (Sum.inr Q)) := congrArg f Sym2.eq_swap
        have e2 : f s(Sum.inr (Sum.inl s), Sum.inr (Sum.inr Q)) =
            f s(Sum.inr (Sum.inr Q), Sum.inr (Sum.inl s)) := congrArg f Sym2.eq_swap
        have e3 : f s(Sum.inr (Sum.inr P), Sum.inr (Sum.inl s)) =
            f s(Sum.inr (Sum.inl s), Sum.inr (Sum.inr P)) := congrArg f Sym2.eq_swap
        omega
    have hopp_PD : ∀ (P : Syntheme6) (d : Duad6) (u w : V),
        G.Adj (Sum.inr (Sum.inr P)) u → G.Adj (Sum.inr (Sum.inl d)) w →
        f s(Sum.inr (Sum.inl d), w) - f s(Sum.inr (Sum.inr P), u) ≤ 24 := by
      intro P d u w hu hw; rcases hgq d P with hdP | ⟨Q, s, hdQ, hsQ, hsP⟩
      · have s1 := hvsp6 (Sum.inr (Sum.inr P)) u (Sum.inr (Sum.inl d)) (by rintro ⟨⟩) hu hdP
        have s2 := hvsp6 (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inr P)) w (by rintro ⟨⟩) hdP hw
        have e1 : f s(Sum.inr (Sum.inl d), Sum.inr (Sum.inr P)) =
            f s(Sum.inr (Sum.inr P), Sum.inr (Sum.inl d)) := congrArg f Sym2.eq_swap
        omega
      · have s1 := hvsp6 (Sum.inr (Sum.inr P)) u (Sum.inr (Sum.inl s)) (by rintro ⟨⟩) hu hsP
        have s2 := hvsp6 (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inr P)) (Sum.inr (Sum.inr Q))
          (by rintro ⟨⟩) hsP hsQ
        have s3 := hvsp6 (Sum.inr (Sum.inr Q)) (Sum.inr (Sum.inl s)) (Sum.inr (Sum.inl d))
          (by rintro ⟨⟩) hsQ hdQ
        have s4 := hvsp6 (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inr Q)) w (by rintro ⟨⟩) hdQ hw
        have e1 : f s(Sum.inr (Sum.inl s), Sum.inr (Sum.inr P)) =
            f s(Sum.inr (Sum.inr P), Sum.inr (Sum.inl s)) := congrArg f Sym2.eq_swap
        have e2 : f s(Sum.inr (Sum.inr Q), Sum.inr (Sum.inl s)) =
            f s(Sum.inr (Sum.inl s), Sum.inr (Sum.inr Q)) := congrArg f Sym2.eq_swap
        have e3 : f s(Sum.inr (Sum.inl d), Sum.inr (Sum.inr Q)) =
            f s(Sum.inr (Sum.inr Q), Sum.inr (Sum.inl d)) := congrArg f Sym2.eq_swap
        omega
    have hstep2 : ∀ (v : V), G.Adj v (Sum.inl ()) → (∃ y : V, y ≠ Sum.inl () ∧ G.Adj v y) →
        ∃ y : V, y ≠ Sum.inl () ∧ G.Adj v y ∧ f s(v, y) - f s(v, Sum.inl ()) ≤ 2 := by
      intro v hv0 ⟨y₀, hy₀, hvy₀⟩; by_contra hno
      have hy0_gt : f s(v, Sum.inl ()) + 2 < f s(v, y₀) := by
        by_contra hle; exact hno ⟨y₀, hy₀, hvy₀, by omega⟩
      rcases hfw1 v _ ⟨Sum.inl (), hv0, rfl⟩ _ ⟨y₀, hvy₀, rfl⟩ (f s(v, Sum.inl ()) + 1)
        (by omega) (by omega) with ⟨c, ⟨y, hvy, rfl⟩, h1, h2⟩
      have hyn : y ≠ Sum.inl () := fun he => by subst he; omega
      exact hno ⟨y, hyn, hvy, by omega⟩
    let S0 := incidentColorFinset G f (Sum.inl ())
    have hS0c : S0.card = 28 := by rw [card_icf G hf, hd0]
    have hne : S0.Nonempty := card_pos.1 (by omega)
    rcases (h_40 G f (Sum.inl ()) _).1 (S0.min'_mem hne) with ⟨x₁, hx₁, hmin⟩
    rcases (h_40 G f (Sum.inl ()) _).1 (S0.max'_mem hne) with
      ⟨x₂, hx₂, hmax'⟩
    have hgap : (27 : ℤ) ≤ f s(x₂, Sum.inl ()) - f s(x₁, Sum.inl ()) := by
      have hc := card_le_card (show S0 ⊆ Finset.Icc (S0.min' hne) (S0.max' hne) from
        fun c hc => mem_Icc.2 ⟨S0.min'_le c hc, S0.le_max' c hc⟩)
      rw [Int.card_Icc, hS0c] at hc; have := S0.min'_le _ (S0.max'_mem hne)
      rw [← hmin, ← hmax'] at hc this
      have e1 : f s(Sum.inl (), x₁) = f s(x₁, Sum.inl ()) := congrArg f Sym2.eq_swap
      have e2 : f s(Sum.inl (), x₂) = f s(x₂, Sum.inl ()) := congrArg f Sym2.eq_swap; omega
    rcases x₁ with ⟨⟩ | (d₁ | P₁)
    · exact hx₁.elim
    · rcases x₂ with ⟨⟩ | (d₂ | P₂)
      · exact hx₂.elim
      · rcases card_pos.1 (by rw [hperD d₁]; omega) with ⟨P₀, hP₀⟩
        rcases hstep2 (Sum.inr (Sum.inl d₁)) hx₁.symm
          ⟨Sum.inr (Sum.inr P₀), by rintro ⟨⟩, (mem_filter.1 hP₀).2⟩ with ⟨y, hyn, hvy, hs1⟩
        obtain ⟨P', rfl⟩ : ∃ P', y = Sum.inr (Sum.inr P') := by
          rcases y with ⟨⟩ | (_ | P'); exacts [(hyn rfl).elim, hvy.elim, ⟨P', rfl⟩]
        have hs2 := hopp_PD P' d₂ (Sum.inr (Sum.inl d₁)) (Sum.inl ()) hvy hx₂.symm
        have e1 : f s(Sum.inr (Sum.inr P'), Sum.inr (Sum.inl d₁)) =
            f s(Sum.inr (Sum.inl d₁), Sum.inr (Sum.inr P')) := congrArg f Sym2.eq_swap
        omega
      · have hs := hopp_DP d₁ P₂ (Sum.inl ()) (Sum.inl ()) hx₁.symm hx₂.symm; omega
    · rcases x₂ with ⟨⟩ | (d₂ | P₂)
      · exact hx₂.elim
      · have hs := hopp_PD P₁ d₂ (Sum.inl ()) (Sum.inl ()) hx₁.symm hx₂.symm; omega
      · rcases card_pos.1 (by rw [P₁.2.1]; omega) with ⟨s₀, hs₀⟩
        rcases hstep2 (Sum.inr (Sum.inr P₁)) hx₁.symm
          ⟨Sum.inr (Sum.inl ⟨s₀, P₁.2.2.1 s₀ hs₀⟩), by rintro ⟨⟩, hs₀⟩ with ⟨y, hyn, hvy, hs1⟩
        obtain ⟨d', rfl⟩ : ∃ d', y = Sum.inr (Sum.inl d') := by
          rcases y with ⟨⟩ | (d' | _); exacts [(hyn rfl).elim, ⟨d', rfl⟩, hvy.elim]
        have hs2 := hopp_DP d' P₂ (Sum.inr (Sum.inr P₁)) (Sum.inl ()) hvy hx₂.symm
        have e1 : f s(Sum.inr (Sum.inl d'), Sum.inr (Sum.inr P₁)) =
            f s(Sum.inr (Sum.inr P₁), Sum.inr (Sum.inl d')) := congrArg f Sym2.eq_swap
        omega
  exact ⟨hconn, hcard, hmax, hwloc⟩

open Finset SimpleGraph in
/-- **Problem 6.4 (exact linear order of growth `Theta(k)` for minimum order and minimum maximum
degree of graphs with local or weak local deficiency at least `k`)**: for every `k >= 1`:
1. Every finite simple graph `G` with `k <= def_loc(G)` has `Delta(G) >= k + 1` and
   `|V(G)| >= k + 2` (and if `G` is bipartite, `Delta(G) >= k + 2` and `|V(G)| >= k + 3`), and
   the same lower bounds hold whenever `k <= def_wloc(G)`.
2. Conversely, there exists a connected simple bipartite graph `G` on `Fin (264 * k + 1)` with
   `Delta(G) = 132 * k` and `k <= def_wloc(G) <= def_loc(G)`, and there exists a connected simple
   graph `H` (specifically `malafiejskiGraph (3 * k + 2)` for `k >= 2`, or `K_3` for `k = 1`) of
   order at most `9 * k + 10` and maximum degree at most `9 * k + 6` with exact `def_loc(H) = k`. -/
theorem problem_6_4_linear_extremal_bounds (k : ℕ) (hk : 1 ≤ k) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ localDef G → k + 1 ≤ G.maxDegree ∧ k + 2 ≤ n) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsBipartite → k ≤ localDef G → k + 2 ≤ G.maxDegree ∧ k + 3 ≤ n) ∧
    (∃ (G : SimpleGraph (Fin (264 * k + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = 132 * k ∧
      k ≤ weakLocalDef G ∧ k ≤ localDef G) ∧
    (∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.Connected ∧ n ≤ 9 * k + 10 ∧ H.maxDegree ≤ 9 * k + 6 ∧ localDef H = k) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n G _ hld; have hv := vizing_localDef_upper_bounds G
    rw [Fintype.card_fin] at hv; exact ⟨by omega, by omega⟩
  · intro n G _ hbip hld; have hkb := konig_bipartite_localDef_upper_bounds G hbip
    rw [Fintype.card_fin] at hkb; exact ⟨by omega, by omega⟩
  · rcases pinsker_bipartite_expander_apex (132 * k) (by omega) with ⟨G, hdec, hc, hb, hmax, hw⟩
    have hw' : k ≤ weakLocalDef G := (show k ≤ 132 * k / 132 by omega).trans hw
    have heq : 2 * (132 * k) + 1 = 264 * k + 1 := by omega
    exact heq ▸ ⟨G, hdec, hc, hb, hmax, hw', hw'.trans (deficiency_hierarchy_and_zero_iff G).1⟩
  · by_cases hk1 : k = 1
    · subst hk1; refine ⟨3, ⊤, inferInstance, Connected.mk fun x y => by
          by_cases h : x = y
          · exact h ▸ Reachable.refl x
          · exact Adj.reachable h,
        by omega, ?_, h_48.2.1⟩
      exact (maxDegree_le_of_forall_degree_le _ 3 fun v =>
        le_of_lt (by
          have hlt := (⊤ : SimpleGraph (Fin 3)).degree_lt_card_verts v
          simp only [Fintype.card_fin] at hlt; exact hlt)).trans
        (by omega)
    · let r := 3 * k + 2; let M0 := malafiejskiGraph r; have hconn0 : M0.Connected := by
        have to0 : ∀ x : Fin 4 ⊕ (Fin 3 × Fin r), M0.Reachable (Sum.inl 0) x := by
          rintro (h | ⟨g, j⟩)
          · fin_cases h
            · exact Reachable.refl _
            · exact (Adj.reachable
                (v := Sum.inr (0, ⟨0, by omega⟩)) (Or.inl rfl)).trans
                (Adj.reachable (Or.inr (Or.inl rfl)))
            · exact (Adj.reachable
                (v := Sum.inr (0, ⟨0, by omega⟩)) (Or.inl rfl)).trans
                (Adj.reachable (Or.inr (Or.inr rfl)))
            · exact (Adj.reachable
                (v := Sum.inr (1, ⟨0, by omega⟩)) (Or.inl rfl)).trans
                (Adj.reachable (Or.inr (Or.inr rfl)))
          · exact Adj.reachable (Or.inl rfl)
        exact Connected.mk fun x y => (to0 x).symm.trans (to0 y)
      have hmax0 : M0.maxDegree ≤ 3 * r :=
        maxDegree_le_of_forall_degree_le M0 (3 * r) fun x => by
          rw [← card_neighborFinset_eq_degree]; rcases x with h | p
          · have hsub : M0.neighborFinset (Sum.inl h) ⊆
                Finset.univ.image (fun q : Fin 3 × Fin r => Sum.inr q) := by
              rintro (h' | q) hy
              · exact ((M0.mem_neighborFinset ..).1 hy).elim
              · exact mem_image_of_mem _ (mem_univ q)
            exact (card_le_card hsub).trans (card_image_le.trans (by simp))
          · have hsub : M0.neighborFinset (Sum.inr p) ⊆
                Finset.univ.image (fun h : Fin 4 => Sum.inl h) := by
              rintro (h' | q) hy
              · exact mem_image_of_mem _ (mem_univ h')
              · exact ((M0.mem_neighborFinset ..).1 hy).elim
            exact (card_le_card hsub).trans (card_image_le.trans (by simp; omega))
      let eM : (Fin 4 ⊕ (Fin 3 × Fin r)) ≃ Fin (4 + 3 * r) := Fintype.equivFinOfCardEq (by simp)
      let H := M0.map eM.toEmbedding; have iso : M0 ≃g H := SimpleGraph.Iso.map eM M0
      refine ⟨4 + 3 * r, H, inferInstance, iso.connected_iff.1 hconn0, by dsimp [r]; omega, ?_, ?_⟩
      · refine (maxDegree_le_of_forall_degree_le H M0.maxDegree fun v => by
          have h1 := iso.symm.degree_eq v; have h2 := M0.degree_le_maxDegree (iso.symm v)
          convert h2 using 1; convert h1.symm).trans (by dsimp [r] at hmax0; omega)
      · rw [← (iso_inv iso).2.1, (malafiejski_exact_deficiency_triple r (by omega)).2.1]
        dsimp [r]; omega

end Arxiv260915873

end
