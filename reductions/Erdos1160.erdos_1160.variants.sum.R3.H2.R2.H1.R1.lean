import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2
import Mathlib.GroupTheory.Frattini

/-!
Partition the weighted count into central roots, wide central descendants,
bounded-width groups, and groups outside the central generator range.
Su and Xia, arXiv:2610.11092v1, Sections 3, 5, and 8 give the estimates.

The wider-root and bounded-width comparisons use the same width threshold
as the sibling reduction by @Msninmx (PR #9599). This reduction targets the
moment bound with exponent 9 rather than a bound on extension templates.
-/

open Filter CategoryTheory
open scoped commutatorElement

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1


private theorem card_le_four {U : Type*} [Finite U] (P Q R S : U → Prop)
    (cover : ∀ u, P u ∨ Q u ∨ R u ∨ S u) :
    Nat.card U ≤ Nat.card {u // P u} + Nat.card {u // Q u} +
      Nat.card {u // R u} + Nat.card {u // S u} := by
  let p : Set U := {u | P u}
  let q : Set U := {u | Q u}
  let r : Set U := {u | R u}
  let s : Set U := {u | S u}
  have h : (Set.univ : Set U) = p ∪ q ∪ r ∪ s := by
    ext u
    have hu := cover u
    change True ↔ ((P u ∨ Q u) ∨ R u) ∨ S u
    tauto
  rw [← Set.ncard_univ, h]
  change (p ∪ q ∪ r ∪ s).ncard ≤ p.ncard + q.ncard + r.ncard + s.ncard
  calc
    _ ≤ (p ∪ q ∪ r).ncard + s.ncard := Set.ncard_union_le _ _
    _ ≤ ((p ∪ q).ncard + r.ncard) + s.ncard :=
      Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ _ :=
      Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le p q) _) _

private theorem combine (m k C D x y z w total : ℕ) (hm : 1 ≤ m)
    (ht : total ≤ x + y + z + w)
    (hx : x ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + 6 * k * m ^ 2 + C * m))
    (hy : y ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + 6 * k * m ^ 2 + D * m))
    (hz : z ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3))
    (hw : w ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)) :
    total ^ 27 * 2 ^ (9 * m ^ 2) ≤
      2 ^ (2 * m ^ 3 + 6 * k * m ^ 2 + (max C D + 54) * m) := by
  let M := max (max x y) (max z w)
  let E := 2 * m ^ 3 + 6 * k * m ^ 2 + max C D * m
  have ht' : total ≤ 4 * M := by
    have h1 : x ≤ M := (le_max_left ..).trans (le_max_left ..)
    have h2 : y ≤ M := (le_max_right ..).trans (le_max_left ..)
    have h3 : z ≤ M := (le_max_left ..).trans (le_max_right ..)
    have h4 : w ≤ M := (le_max_right ..).trans (le_max_right ..)
    omega
  have eC : 2 * m ^ 3 + 6 * k * m ^ 2 + C * m ≤ E :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left ..)) _
  have eD : 2 * m ^ 3 + 6 * k * m ^ 2 + D * m ≤ E :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right ..)) _
  have es : 2 * m ^ 3 ≤ E := by dsimp [E]; omega
  have hx' := hx.trans (Nat.pow_le_pow_right (Nat.two_pos) eC)
  have hy' := hy.trans (Nat.pow_le_pow_right (Nat.two_pos) eD)
  have hz' := hz.trans (Nat.pow_le_pow_right (Nat.two_pos) es)
  have hw' := hw.trans (Nat.pow_le_pow_right (Nat.two_pos) es)
  have hM : M ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ E := by
    dsimp [M]
    simp only [max_def]
    split_ifs <;> assumption
  calc
    _ ≤ (4 * M) ^ 27 * 2 ^ (9 * m ^ 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht' _)
    _ = 2 ^ 54 * (M ^ 27 * 2 ^ (9 * m ^ 2)) := by
      rw [mul_pow, mul_assoc, show (4 : ℕ)^27 = 2^54 by decide]
    _ ≤ 2 ^ 54 * 2 ^ E := Nat.mul_le_mul_left _ hM
    _ = 2 ^ (54 + E) := (pow_add ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [E]
      nlinarith only [hm]
/-- Central roots. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop,
    let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ m}
    let G (c : X) : FiniteGrp.{0} := c.property.choose
    let U := (c : X) × (Fin k → MulAut (G c))
    let strip (u : U) :=
      let d := Nat.log 2 (frattini (G u.1)).index
      1000 * (2 * m - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * m) ≤ 2 * d
    let F (u : U) := Subgroup.closure (Set.range fun x : G u.1 => x * x)
    let K (u : U) := Subgroup.closure
      (Set.range (fun x : F u => x.val * x.val) ∪
        Set.range (fun z : F u × G u.1 => ⁅z.1.val, z.2⁆))
    Nat.card {u : U // strip u ∧ K u = ⊥} ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + 6 * k * m ^ 2 + C * m)

/-- Central descendants with wide root quotient. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ᶠ m : ℕ in atTop,
    let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ m}
    let G (c : X) : FiniteGrp.{0} := c.property.choose
    let U := (c : X) × (Fin k → MulAut (G c))
    let strip (u : U) :=
      let d := Nat.log 2 (frattini (G u.1)).index
      1000 * (2 * m - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * m) ≤ 2 * d
    let F (u : U) := Subgroup.closure (Set.range fun x : G u.1 => x * x)
    let K (u : U) := Subgroup.closure
      (Set.range (fun x : F u => x.val * x.val) ∪
        Set.range (fun z : F u × G u.1 => ⁅z.1.val, z.2⁆))
    let width (u : U) := 2 ^ (192 * ((k + 1) * 1000)) * Nat.card (K u)
    Nat.card {u : U // strip u ∧ K u ≠ ⊥ ∧ width u ≤ Nat.card (F u)} ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3 + 6 * k * m ^ 2 + C * m)

/-- Bounded-width groups, using the unweighted saving to absorb automorphisms. -/
def H3 : Prop :=
  ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
    let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ m}
    let G (c : X) : FiniteGrp.{0} := c.property.choose
    let U := (c : X) × (Fin k → MulAut (G c))
    let F (u : U) := Subgroup.closure (Set.range fun x : G u.1 => x * x)
    let K (u : U) := Subgroup.closure
      (Set.range (fun x : F u => x.val * x.val) ∪
        Set.range (fun z : F u × G u.1 => ⁅z.1.val, z.2⁆))
    let width (u : U) := 2 ^ (192 * ((k + 1) * 1000)) * Nat.card (K u)
    Nat.card {u : U // Nat.card (F u) ≤ width u} ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

/-- Groups outside the central range, using the strict cubic saving. -/
def H4 : Prop :=
  ∀ k : ℕ, ∀ᶠ m : ℕ in atTop,
    let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ m}
    let G (c : X) : FiniteGrp.{0} := c.property.choose
    let U := (c : X) × (Fin k → MulAut (G c))
    let strip (u : U) :=
      let d := Nat.log 2 (frattini (G u.1)).index
      1000 * (2 * m - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * m) ≤ 2 * d
    Nat.card {u : U // ¬ strip u} ^ 27 * 2 ^ (9 * m ^ 2) ≤ 2 ^ (2 * m ^ 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2.H1 := by
  intro h1 h2 h3 h4 k
  obtain ⟨C, hC⟩ := h1 k
  obtain ⟨D, hD⟩ := h2 k
  refine ⟨max C D + 54, ?_⟩
  filter_upwards [hC, hD, h3 k, h4 k, eventually_ge_atTop 1] with m hr hw hb ho hm
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ m}
  let G (c : X) : FiniteGrp.{0} := c.property.choose
  let U := (c : X) × (Fin k → MulAut (G c))
  let strip (u : U) :=
    let d := Nat.log 2 (frattini (G u.1)).index
    1000 * (2 * m - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * m) ≤ 2 * d
  let F (u : U) := Subgroup.closure (Set.range fun x : G u.1 => x * x)
  let K (u : U) := Subgroup.closure
    (Set.range (fun x : F u => x.val * x.val) ∪
      Set.range (fun z : F u × G u.1 => ⁅z.1.val, z.2⁆))
  let width (u : U) := 2 ^ (192 * ((k + 1) * 1000)) * Nat.card (K u)

  let P (u : U) := strip u ∧ K u = ⊥
  let Q (u : U) := strip u ∧ K u ≠ ⊥ ∧ width u ≤ Nat.card (F u)
  let R (u : U) := Nat.card (F u) ≤ width u
  let S (u : U) := ¬ strip u
  have finiteClasses : X.Finite := by
    classical
    let T := {op : Fin (2 ^ m) → Fin (2 ^ m) → Fin (2 ^ m) //
      ∃ h : Group (Fin (2 ^ m)), h.mul = op}
    let : Finite T := inferInstance
    let model (t : T) := @FiniteGrp.of (Fin (2 ^ m)) t.property.choose inferInstance
    let code (t : T) := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (model t)
    apply (Set.finite_range code).subset
    rintro _ ⟨B, hB, rfl⟩
    let e : Fin (2 ^ m) ≃ B :=
      (Nat.equivFinOfCardPos (α := B) Nat.card_pos.ne' |>.trans (finCongr hB)).symm
    let law := e.group
    let t : T := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    let mulEquiv : model t ≃* B :=
      { e with
        map_mul' := fun x y => by
          change e (t.property.choose.mul x y) = e x * e y
          rw [congrFun (congrFun t.property.choose_spec x) y]
          exact e.apply_symm_apply (e x * e y) }
    exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) mulEquiv.toGrpIso⟩
  let : Finite X := finiteClasses.to_subtype
  let (A : FiniteGrp.{0}) : Finite (MulAut A) :=
    Finite.of_injective (fun f : MulAut A => (f : A → A)) DFunLike.coe_injective
  have hcount := card_le_four P Q R S (by
    intro u
    by_cases hs : strip u
    · by_cases hk : K u = ⊥
      · exact Or.inl ⟨hs, hk⟩
      · by_cases hg : width u ≤ Nat.card (F u)
        · exact Or.inr (Or.inl ⟨hs, hk, hg⟩)
        · exact Or.inr (Or.inr (Or.inl (le_of_lt (lt_of_not_ge hg))))
    · exact Or.inr (Or.inr (Or.inr hs)))
  exact combine m k C D _ _ _ _ _ hm hcount hr hw hb ho

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R2_H1_R1
