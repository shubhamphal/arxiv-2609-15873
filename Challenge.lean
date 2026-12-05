module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Arxiv260915873

open Finset in
def IsProperEdgeColoring {V : Type*} (G : SimpleGraph V) (f : Sym2 V → ℤ) : Prop :=
  ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∀ ⦃v : V⦄, v ∈ e₁ → v ∈ e₂ → f e₁ ≠ f e₂

def incidentColors {V : Type*} (G : SimpleGraph V) (f : Sym2 V → ℤ) (v : V) : Set ℤ :=
  {c : ℤ | ∃ u : V, G.Adj v u ∧ f s(v, u) = c}

def IsIntInterval (A : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ x : ℤ, a ≤ x → x ≤ b → x ∈ A

def IsIntervalColorable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧ ∀ v : V, IsIntInterval (incidentColors G f v)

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

noncomputable def deficiency {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ p : V → ℕ, (∑ v : V, p v) = k ∧ IsIntervalColorable (addPendants G p)}

noncomputable def localDef {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ p : V → ℕ, (∀ v : V, p v ≤ k) ∧ IsIntervalColorable (addPendants G p)}

def SetWeakLocalDefLe (A : Set ℤ) (k : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ x : ℤ, a ≤ x → x + (k : ℤ) < b → ∃ c ∈ A, x ≤ c ∧ c ≤ x + (k : ℤ)

noncomputable def weakLocalDef {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
    ∀ v : V, SetWeakLocalDefLe (incidentColors G f v) k}

def finsetLocalDef (A : Finset ℤ) : ℕ :=
  if h : A.Nonempty then (A.max' h - A.min' h + 1).toNat - A.card else 0

def incidentColorFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Sym2 V → ℤ) (v : V) : Finset ℤ :=
  (G.neighborFinset v).image (fun u => f s(v, u))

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

def IsCompleteMultipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (part : V → Fin r), 1 ≤ r ∧ Function.Surjective part ∧
    ∀ u v : V, G.Adj u v ↔ part u ≠ part v

def completeMultipartiteGraph {r : ℕ} (sz : Fin r → ℕ) :
    SimpleGraph (Σ s : Fin r, Fin (sz s)) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

noncomputable def maxWeakLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.maxDegree = Delta ∧ weakLocalDef G = k}

noncomputable def maxLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.maxDegree = Delta ∧ localDef G = k}

noncomputable def maxBipWeakLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsBipartite ∧ G.maxDegree = Delta ∧ weakLocalDef G = k}

noncomputable def maxBipLocalDefByDeg (Delta : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsBipartite ∧ G.maxDegree = Delta ∧ localDef G = k}

noncomputable def maxWeakLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), weakLocalDef G = k}

noncomputable def maxLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), localDef G = k}

noncomputable def maxBipWeakLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.IsBipartite ∧ weakLocalDef G = k}

noncomputable def maxBipLocalDefByOrder (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.IsBipartite ∧ localDef G = k}

def leafCount {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  (Finset.univ.filter fun v : V => T.degree v = 1).card

noncomputable def maxPathIncidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ :=
  sSup {m : ℕ | ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧
    (T.edgeFinset.filter fun e => ∃ w ∈ p.support, w ∈ e).card = m}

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

def balancedTernaryTree (h : ℕ) :
    SimpleGraph (Σ d : Fin (h + 1), Fin d.1 → Fin 3) where
  Adj x y :=
    (∃ hd : x.1.1 + 1 = y.1.1, ∀ i : Fin x.1.1, x.2 i = y.2 ⟨i.1, hd ▸ Nat.lt_succ_of_lt i.2⟩) ∨
    (∃ hd : y.1.1 + 1 = x.1.1, ∀ i : Fin y.1.1, y.2 i = x.2 ⟨i.1, hd ▸ Nat.lt_succ_of_lt i.2⟩)
  symm := ⟨fun _ _ hxy => hxy.symm⟩
  loopless := ⟨fun x hx => hx.elim (fun ⟨hd, _⟩ => Nat.succ_ne_self x.1.1 hd)
    (fun ⟨hd, _⟩ => Nat.succ_ne_self x.1.1 hd)⟩

def projPlaneNormVec (F : Type*) [Zero F] [One F] (v : Fin 3 → F) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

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

abbrev Duad6 : Type := {s : Finset (Fin 6) // s.card = 2}

abbrev Syntheme6 : Type :=
  {P : Finset (Finset (Fin 6)) //
    P.card = 3 ∧ (∀ s ∈ P, s.card = 2) ∧ ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t}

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

theorem pendant_deficiency_characterizations {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    deficiency G = sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      (∑ v : V, finsetLocalDef (incidentColorFinset G f v)) = k} ∧
    localDef G = sInf {k : ℕ | ∃ f : Sym2 V → ℤ, IsProperEdgeColoring G f ∧
      ∀ v : V, finsetLocalDef (incidentColorFinset G f v) ≤ k} ∧
    localDef G = sInf {k : ℕ | IsIntervalColorable (addPendants G (fun _ => k))} := by sorry

theorem deficiency_hierarchy_and_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    weakLocalDef G ≤ localDef G ∧ localDef G ≤ deficiency G ∧
    (weakLocalDef G = 0 ↔ IsIntervalColorable G) ∧
    (localDef G = 0 ↔ IsIntervalColorable G) ∧
    (deficiency G = 0 ↔ IsIntervalColorable G) := by sorry

theorem disjointUnion_deficiency_triple {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    deficiency (graphDisjointUnion G₁ G₂) = deficiency G₁ + deficiency G₂ ∧
    localDef (graphDisjointUnion G₁ G₂) = max (localDef G₁) (localDef G₂) ∧
    weakLocalDef (graphDisjointUnion G₁ G₂) = max (weakLocalDef G₁) (weakLocalDef G₂) := by sorry

theorem vizing_localDef_upper_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    weakLocalDef G ≤ localDef G ∧ localDef G ≤ G.maxDegree - 1 ∧
    localDef G ≤ Fintype.card V - 2 := by sorry

theorem konig_bipartite_localDef_upper_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    weakLocalDef G ≤ localDef G ∧ localDef G ≤ G.maxDegree - 2 ∧
    localDef G ≤ Fintype.card V - 3 ∧ (G.maxDegree ≤ 2 → IsIntervalColorable G) := by sorry

theorem weakLocalDef_completeMultipartite_le_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : IsCompleteMultipartite G) : weakLocalDef G ≤ 1 := by sorry

theorem problem_6_6_no_completeMultipartite_weakLocalDef_two :
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), IsCompleteMultipartite G ∧ weakLocalDef G = 2 := by sorry

open Finset SimpleGraph in
theorem completeMultipartite_weakLocalDef_dichotomy {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsCompleteMultipartite G) :
    (weakLocalDef G = 0 ↔ IsIntervalColorable G) ∧
    (weakLocalDef G = 1 ↔ ¬ IsIntervalColorable G) ∧
    (Odd (Fintype.card V) → (Fintype.card V - 1) * G.maxDegree < 2 * G.edgeFinset.card →
      weakLocalDef G = 1) := by sorry

open Finset SimpleGraph in
theorem completeMultipartite_localDef_le_one_families :
    (∀ r a : ℕ, 1 ≤ r → 1 ≤ a → localDef (completeMultipartiteGraph (fun _ : Fin r => a)) ≤ 1 ∧
      (r = 1 ∨ r % 2 = 0 → localDef (completeMultipartiteGraph (fun _ : Fin r => a)) = 0)) ∧
    (∀ r m : ℕ, 1 ≤ m → localDef (completeMultipartiteGraph
        (fun s : Fin (r + 1) => if s.1 = 0 then m else 1)) ≤ 1) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → deficiency (completeMultipartiteGraph
        (fun i : Fin 3 => if i.1 = 0 then a else if i.1 = 1 then b else 1)) ≤ 1 ∧
      localDef (completeMultipartiteGraph
        (fun i : Fin 3 => if i.1 = 0 then a else if i.1 = 1 then b else 1)) ≤ 1) := by sorry

theorem pinsker_bipartite_expander_apex (n : ℕ) (hn : 132 ≤ n) :
    ∃ (G : SimpleGraph (Fin (2 * n + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = n ∧ n / 132 ≤ weakLocalDef G := by sorry

theorem problem_6_1_max_deficiency_by_maxDegree (Delta : ℕ) (hD : 132 ≤ Delta) :
    Delta / 132 ≤ maxBipWeakLocalDefByDeg Delta ∧
    maxBipWeakLocalDefByDeg Delta ≤ maxWeakLocalDefByDeg Delta ∧
    maxWeakLocalDefByDeg Delta ≤ maxLocalDefByDeg Delta ∧
    maxLocalDefByDeg Delta ≤ Delta - 1 ∧
    maxBipWeakLocalDefByDeg Delta ≤ maxBipLocalDefByDeg Delta ∧
    maxBipLocalDefByDeg Delta ≤ Delta - 2 := by sorry

theorem problem_6_1_max_deficiency_by_order (N : ℕ) (hN : 265 ≤ N) :
    (N - 2) / 264 ≤ maxBipWeakLocalDefByOrder N ∧
    maxBipWeakLocalDefByOrder N ≤ maxWeakLocalDefByOrder N ∧
    maxWeakLocalDefByOrder N ≤ maxLocalDefByOrder N ∧
    maxLocalDefByOrder N ≤ N - 2 ∧
    maxBipWeakLocalDefByOrder N ≤ maxBipLocalDefByOrder N ∧
    maxBipLocalDefByOrder N ≤ N - 3 := by sorry

open Finset SimpleGraph in
theorem projectivePlane_apex_localDef_lower_bound (F : Type*) [Field F] [Fintype F]
    [DecidablePred (projPlaneNormVec F)] [DecidableRel (projPlaneApexGraph F).Adj] :
    let q := Fintype.card F; let G := projPlaneApexGraph F
    G.Connected ∧ G.IsBipartite ∧
    Fintype.card (Unit ⊕ {v : Fin 3 → F // projPlaneNormVec F v} ⊕
      {l : Fin 3 → F // projPlaneNormVec F l}) = 2 * (q ^ 2 + q + 1) + 1 ∧
    G.maxDegree = q ^ 2 + q + 1 ∧
    q ^ 2 + q ≤ 3 * localDef G + 3 * q + 2 := by sorry

theorem projectivePlane_apex_primePower (p m : ℕ) [Fact (Nat.Prime p)] (hm : 1 ≤ m) :
    let q := p ^ m
    ∃ (G : SimpleGraph (Fin (2 * (q ^ 2 + q + 1) + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = q ^ 2 + q + 1 ∧
      q ^ 2 + q ≤ 3 * localDef G + 3 * q + 2 := by sorry

open SimpleGraph in
theorem generalizedHertz_weakLocalDef_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    (∀ k : ℕ, (k + 1) * (maxPathIncidentEdges T + 1) + 1 < leafCount T →
      k + 1 ≤ weakLocalDef (generalizedHertzGraph T)) ∧
    (leafCount T - 2) / (maxPathIncidentEdges T + 1) ≤
      weakLocalDef (generalizedHertzGraph T) ∧
    leafCount T ≤ deficiency (generalizedHertzGraph T) + maxPathIncidentEdges T + 2 := by sorry

open SimpleGraph in
theorem tree_leafCount_extremal_barrier {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    leafCount T ^ 6 ≤ 3 ^ (maxPathIncidentEdges T + 4) := by sorry

open SimpleGraph in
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
    3 ^ h ≤ deficiency G + 6 * h - 1 := by sorry

open SimpleGraph in
theorem malafiejski_exact_deficiency_triple (r : ℕ) (hr : 5 ≤ r) :
    deficiency (malafiejskiGraph r) = r - 4 ∧
    localDef (malafiejskiGraph r) = (r - 2) / 3 ∧
    weakLocalDef (malafiejskiGraph r) = 1 := by sorry

open SimpleGraph in
theorem hertz_exact_deficiency_and_localDef (p q : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q)
    (hD : p + 2 * q + 2 < p * q) :
    let D := p * q - p - 2 * q - 2; let G := hertzGraph p q
    G.Connected ∧ G.IsBipartite ∧ deficiency G = D ∧ localDef G = (D + 4) / 5 := by sorry

open SimpleGraph in
theorem hertz_twoFan_exact_weakLocalDef (m q : ℕ) (hm : 1 ≤ m)
    (hq : (2 * m ^ 2 + 3 * m + 1) / 2 + 1 ≤ q) :
    weakLocalDef (hertzGraph (2 * (m + 1)) q) = m := by sorry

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
          deficiency G = k ∧ localDef G = l ∧ weakLocalDef G = m) := by sorry

open SimpleGraph in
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
  sorry

open SimpleGraph in
theorem problem_6_3_tutteCoxeterPartialApex [Fintype Syntheme6]
    [DecidableRel tutteCoxeterPartialApex.Adj] :
    tutteCoxeterPartialApex.Connected ∧
    Fintype.card (Unit ⊕ Duad6 ⊕ Syntheme6) = 31 ∧
    tutteCoxeterPartialApex.maxDegree = 28 ∧
    2 ≤ weakLocalDef tutteCoxeterPartialApex := by sorry

open Finset SimpleGraph in
theorem problem_6_4_linear_extremal_bounds (k : ℕ) (hk : 1 ≤ k) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      k ≤ localDef G → k + 1 ≤ G.maxDegree ∧ k + 2 ≤ n) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsBipartite → k ≤ localDef G → k + 2 ≤ G.maxDegree ∧ k + 3 ≤ n) ∧
    (∃ (G : SimpleGraph (Fin (264 * k + 1))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.maxDegree = 132 * k ∧
      k ≤ weakLocalDef G ∧ k ≤ localDef G) ∧
    (∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.Connected ∧ n ≤ 9 * k + 10 ∧ H.maxDegree ≤ 9 * k + 6 ∧ localDef H = k) := by sorry

end Arxiv260915873

end
