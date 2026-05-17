/-
Copyright (c) 2026 [Your Name] and [Partner's Name (if applicable)]. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: [Your Name], [Partner's Name (if applicable)]
-/

import LeanFinalProject.Kruskal.Basic

set_option maxHeartbeats 1600000

namespace Kruskal

def SymAdj {n : ℕ} (edges : List (WEdge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ edges, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)

def Reach {n : ℕ} (edges : List (WEdge n)) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (SymAdj edges)

def totalWeight {n : ℕ} (edges : List (WEdge n)) : ℕ := (edges.map WEdge.weight).sum

def SpansLike {n : ℕ} (F E : List (WEdge n)) : Prop :=
  ∀ u v : Fin n, Reach E u v → Reach F u v

lemma symAdj_symm {n : ℕ} {edges : List (WEdge n)} {u v : Fin n}
    (h : SymAdj edges u v) : SymAdj edges v u :=
  h.imp fun _ he => ⟨he.1, he.2.symm⟩

lemma symAdj_mono {n : ℕ} {e1 e2 : List (WEdge n)} {u v : Fin n}
    (h : SymAdj e1 u v) (hs : ∀ e ∈ e1, e ∈ e2) : SymAdj e2 u v :=
  h.imp fun _ he => ⟨hs _ he.1, he.2⟩

lemma reach_symm {n : ℕ} {edges : List (WEdge n)} {u v : Fin n}
    (h : Reach edges u v) : Reach edges v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih =>
    exact (Relation.ReflTransGen.single (symAdj_symm hcd)).trans ih

lemma reach_mono {n : ℕ} {e1 e2 : List (WEdge n)} {u v : Fin n}
    (h : Reach e1 u v) (hs : ∀ e ∈ e1, e ∈ e2) : Reach e2 u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact ih.tail (symAdj_mono hcd hs)

lemma reach_of_mem {n : ℕ} {edges : List (WEdge n)} {e : WEdge n}
    (he : e ∈ edges) : Reach edges e.u e.v :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma reach_lift {n : ℕ} {edges edges' : List (WEdge n)}
    (h : ∀ a b, SymAdj edges a b → Reach edges' a b)
    {u v : Fin n} (hr : Reach edges u v) : Reach edges' u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact ih.trans (h _ _ hcd)

lemma reach_cons_iff {n : ℕ} {g : WEdge n} {rest : List (WEdge n)} {a b : Fin n} :
    Reach (g :: rest) a b ↔
      Reach rest a b ∨
      (Reach rest a g.u ∧ Reach rest g.v b) ∨
      (Reach rest a g.v ∧ Reach rest g.u b) := by
  have mono : ∀ {x y}, Reach rest x y → Reach (g :: rest) x y :=
    fun h => reach_mono h fun _ => List.mem_cons_of_mem _
  have gadj : Reach (g :: rest) g.u g.v :=
    Relation.ReflTransGen.single ⟨g, List.mem_cons_self .., Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨fun h => ?_, ?_⟩
  · induction' h with c d hcd ih
    · exact Or.inl .refl
    · rcases ih with ⟨e, he, he'⟩
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all +decide [Reach]
      · rcases he with rfl | he
        · aesop
        · rename_i h
          rcases h with h | h | h
          · exact Or.inl <| h.tail ⟨e, he, by tauto⟩
          · exact Or.inr <| Or.inl ⟨h.1, h.2.tail ⟨e, he, by tauto⟩⟩
          · exact Or.inr <| Or.inr ⟨h.1, h.2.tail ⟨e, he, by tauto⟩⟩
      · grind +locals
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mono h
    · exact (mono h1).trans (gadj.trans (mono h2))
    · exact (mono h1).trans ((reach_symm gadj).trans (mono h2))

lemma reach_mem_iff {n : ℕ} {l1 l2 : List (WEdge n)}
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) {a b : Fin n} :
    Reach l1 a b ↔ Reach l2 a b := by
  grind +suggestions

@[simp] lemma totalWeight_nil {n : ℕ} : totalWeight ([] : List (WEdge n)) = 0 := by
  simp [totalWeight]

lemma totalWeight_erase {n : ℕ} (edges : List (WEdge n)) (e : WEdge n)
    (he : e ∈ edges) :
    totalWeight edges = e.weight + totalWeight (edges.erase e) := by
  unfold totalWeight
  exact Eq.symm (List.sum_map_erase WEdge.weight he)

end Kruskal
