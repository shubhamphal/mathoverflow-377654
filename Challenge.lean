module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.Ring

@[expose] public section

set_option maxSynthPendingDepth 3

namespace Mathoverflow377654

universe u v

noncomputable def augIdeal (K : Type u) [CommSemiring K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))

def ringSocle (A : Type*) [CommRing A] : Ideal A := sSup {N : Ideal A | IsAtom N}

def IsFrobeniusQuotient (K : Type u) [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  1 ≤ n ∧ I ≤ augIdeal K n ^ 2 ∧ Module.Finite K (MvPolynomial (Fin n) K ⧸ I) ∧
    Module.finrank K (ringSocle (MvPolynomial (Fin n) K ⧸ I)) = 1

def IsFrobeniusLinearForm (K : Type u) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (φ : A →ₗ[K] K) : Prop :=
  ∀ a : A, a ≠ 0 → ∃ b : A, φ (a * b) ≠ 0

def IsUnitCoeffIdeal (K : Type u) [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ G : Set (MvPolynomial (Fin n) K), I = Ideal.span G ∧
    ∀ p ∈ G, p ∈ augIdeal K n ^ 2 ∧
      ∃ (S : Finset (Fin n →₀ ℕ)) (ε : (Fin n →₀ ℕ) → K), (∀ d ∈ S, ε d = 1 ∨ ε d = -1) ∧
        p = ∑ d ∈ S, MvPolynomial.monomial d (ε d)

def IsMonomialKBasis (K : Type u) [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (B : Set (MvPolynomial (Fin n) K ⧸ I)) : Prop :=
  (1 : MvPolynomial (Fin n) K ⧸ I) ∈ B ∧
  (∀ i : Fin n, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ B) ∧
  (∀ b ∈ B, ∃ e : Fin n →₀ ℕ, b = Ideal.Quotient.mk I (MvPolynomial.monomial e 1)) ∧
  LinearIndependent K ((↑) : B → MvPolynomial (Fin n) K ⧸ I) ∧
  Submodule.span K B = ⊤

def IsUnrestrictedMonomialKBasis (K : Type u) [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (B : Set (MvPolynomial (Fin n) K ⧸ I)) : Prop :=
  (∀ b ∈ B, ∃ e : Fin n →₀ ℕ, b = Ideal.Quotient.mk I (MvPolynomial.monomial e 1)) ∧
  LinearIndependent K ((↑) : B → MvPolynomial (Fin n) K ⧸ I) ∧
  Submodule.span K B = ⊤

def divLe {A : Type*} [CommSemiring A] (a b : A) : Prop := a ∈ Ideal.span ({b} : Set A)

def monDivLe {K : Type u} [CommRing K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (a b : MvPolynomial (Fin n) K ⧸ I) : Prop :=
  ∃ e : Fin n →₀ ℕ, a = Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : K)) * b

def scalarMonDivLe {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K))
    (a b : MvPolynomial (Fin n) K ⧸ I) : Prop :=
  ∃ (c : K) (e : Fin n →₀ ℕ), c ≠ 0 ∧ a = c • (Ideal.Quotient.mk I (MvPolynomial.monomial e 1) * b)

def IsLatticeUnder {α : Type*} (r : α → α → Prop) (B : Set α) : Prop := (∀ a ∈ B, r a a) ∧
  (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, r a b → r b c → r a c) ∧
  (∀ a ∈ B, ∀ b ∈ B, r a b → r b a → a = b) ∧
  (∀ a ∈ B, ∀ b ∈ B, ∃ u ∈ B, r a u ∧ r b u ∧ ∀ w ∈ B, r a w → r b w → r u w) ∧
  (∀ a ∈ B, ∀ b ∈ B, ∃ l ∈ B, r l a ∧ r l b ∧ ∀ w ∈ B, r w a → r w b → r w l)

def HasMonomialLatticeBasis (K : Type u) [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ B : Set (MvPolynomial (Fin n) K ⧸ I), IsMonomialKBasis K I B ∧ IsLatticeUnder divLe B

def HasRawMonomialLatticeBasis (K : Type u) [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ S : Set (Fin n →₀ ℕ), (0 : Fin n →₀ ℕ) ∈ S ∧ (∀ i : Fin n, Finsupp.single i 1 ∈ S) ∧
    LinearIndependent K (fun e : S => Ideal.Quotient.mk I (MvPolynomial.monomial e.1 (1 : K))) ∧
    Submodule.span K
      ((fun e : Fin n →₀ ℕ => Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : K))) '' S) = ⊤ ∧
    IsLatticeUnder (fun d e : Fin n →₀ ℕ => e ≤ d) S

noncomputable def maxIdealQuot (K : Type u) [CommRing K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Fin n) K ⧸ I) :=
  Ideal.map (Ideal.Quotient.mk I) (augIdeal K n)

def HasSocleDegree (K : Type u) [CommRing K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (s : ℕ) : Prop :=
  maxIdealQuot K I ^ s ≠ ⊥ ∧ maxIdealQuot K I ^ (s + 1) = ⊥

def OrderIsoSet {α β : Type*} (r : α → α → Prop) (B : Set α)
    (s : β → β → Prop) (C : Set β) : Prop :=
  ∃ f : B ≃ C, ∀ x y : B, r x.1 y.1 ↔ s (f x).1 (f y).1

def IsRealizableLattice (K : Type u) [Field K] (L : Type v) [PartialOrder L] : Prop :=
  ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) (B : Set (MvPolynomial (Fin n) K ⧸ I)),
    IsFrobeniusQuotient K I ∧ IsMonomialKBasis K I B ∧
    ∃ f : B ≃ L, ∀ x y : B, divLe x.1 y.1 ↔ f x ≤ f y

def IsUnitCoeffRealizableLattice (K : Type u) [Field K] (L : Type v) [PartialOrder L] : Prop :=
  ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)) (B : Set (MvPolynomial (Fin n) K ⧸ I)),
    IsFrobeniusQuotient K I ∧ IsUnitCoeffIdeal K I ∧ IsMonomialKBasis K I B ∧
    ∃ f : B ≃ L, ∀ x y : B, divLe x.1 y.1 ↔ f x ≤ f y

def exclusiveLower {L : Type v} [PartialOrder L] [OrderTop L] (c : L) : Set L :=
  {x : L | x ≤ c ∧ ∀ c' : L, c' ⋖ ⊤ → c' ≠ c → ¬ x ≤ c'}

inductive StackedDiamond : Type
  | bot : StackedDiamond
  | atomL : StackedDiamond
  | atomR : StackedDiamond
  | mid : StackedDiamond
  | coatomL : StackedDiamond
  | coatomR : StackedDiamond
  | top : StackedDiamond

def stackedDiamondLe : StackedDiamond → StackedDiamond → Prop
  | .bot, _ => True
  | .atomL, .atomL | .atomL, .mid | .atomL, .coatomL | .atomL, .coatomR | .atomL, .top => True
  | .atomR, .atomR | .atomR, .mid | .atomR, .coatomL | .atomR, .coatomR | .atomR, .top => True
  | .mid, .mid | .mid, .coatomL | .mid, .coatomR | .mid, .top => True
  | .coatomL, .coatomL | .coatomL, .top => True
  | .coatomR, .coatomR | .coatomR, .top => True
  | .top, .top => True
  | _, _ => False

theorem isFrobeniusQuotient_iff_local_frobenius (K : Type u) [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (hn : 1 ≤ n) (hI : I ≤ augIdeal K n ^ 2)
    (hfin : Module.Finite K (MvPolynomial (Fin n) K ⧸ I)) :
    IsFrobeniusQuotient K I ↔ IsLocalRing (MvPolynomial (Fin n) K ⧸ I) ∧
      ∃ φ : (MvPolynomial (Fin n) K ⧸ I) →ₗ[K] K, IsFrobeniusLinearForm K φ := by
  sorry

theorem exists_unitCoeff_counterexample_of_six_le (K : Type u) [Field K] {d : ℕ} (hd : 6 ≤ d) :
    ∃ I : Ideal (MvPolynomial (Fin 2) K), IsFrobeniusQuotient K I ∧ IsUnitCoeffIdeal K I ∧
      Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) = d ∧
      HasSocleDegree K I (d - 3) ∧
      ∀ B : Set (MvPolynomial (Fin 2) K ⧸ I), IsUnrestrictedMonomialKBasis K I B →
        ¬ IsLatticeUnder divLe B ∧
        ¬ IsLatticeUnder (monDivLe I) B ∧
        ¬ IsLatticeUnder (scalarMonDivLe I) B := by
  sorry

theorem sharp_dimension_threshold (K : Type u) [Field K] (d : ℕ) :
    (∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)), IsFrobeniusQuotient K I →
      Module.finrank K (MvPolynomial (Fin n) K ⧸ I) = d →
      HasMonomialLatticeBasis K I) ↔ d ≤ 5 := by
  sorry

theorem not_mathoverflow_377654 :
    (¬ ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) (ZMod 2))),
      IsFrobeniusQuotient (ZMod 2) I → HasMonomialLatticeBasis (ZMod 2) I) ∧
    (¬ ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) (ZMod 3))),
      IsFrobeniusQuotient (ZMod 3) I → HasMonomialLatticeBasis (ZMod 3) I) ∧
    (∀ (K : Type u) [Field K], ∃ I : Ideal (MvPolynomial (Fin 2) K),
        IsFrobeniusQuotient K I ∧ IsUnitCoeffIdeal K I ∧
        Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) = 6 ∧
        ¬ HasMonomialLatticeBasis K I) := by
  sorry

theorem no_lattice_basis_all_orders (K : Type u) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ I : Ideal (MvPolynomial (Fin n) K), IsFrobeniusQuotient K I ∧ IsUnitCoeffIdeal K I ∧
      (∀ B : Set (MvPolynomial (Fin n) K ⧸ I), IsUnrestrictedMonomialKBasis K I B →
        ¬ IsLatticeUnder divLe B ∧
        ¬ IsLatticeUnder (monDivLe I) B ∧
        ¬ IsLatticeUnder (scalarMonDivLe I) B) ∧
      ¬ HasRawMonomialLatticeBasis K I := by
  sorry

theorem sharp_socle_degree_and_generators (K : Type u) [Field K] :
    (∀ I : Ideal (MvPolynomial (Fin 1) K), IsFrobeniusQuotient K I → HasMonomialLatticeBasis K I) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ I : Ideal (MvPolynomial (Fin n) K),
        IsFrobeniusQuotient K I → HasSocleDegree K I 2 → HasMonomialLatticeBasis K I) ∧
      (∃ (I : Ideal (MvPolynomial (Fin n) K)) (B : Set (MvPolynomial (Fin n) K ⧸ I)),
        IsFrobeniusQuotient K I ∧ IsUnitCoeffIdeal K I ∧ HasSocleDegree K I 2 ∧
        Module.finrank K (MvPolynomial (Fin n) K ⧸ I) = n + 2 ∧
        IsMonomialKBasis K I B ∧ IsLatticeUnder divLe B ∧
        ∀ b ∈ B, b ≠ 1 → (∀ i : Fin n, b ≠ Ideal.Quotient.mk I (MvPolynomial.X i)) →
          ∀ x ∈ B, divLe b x)) ∧
    (∀ n s : ℕ, 2 ≤ n → 3 ≤ s → ∃ I : Ideal (MvPolynomial (Fin n) K),
        IsFrobeniusQuotient K I ∧ IsUnitCoeffIdeal K I ∧ HasSocleDegree K I s ∧
        ∀ B : Set (MvPolynomial (Fin n) K ⧸ I), IsUnrestrictedMonomialKBasis K I B →
          ¬ IsLatticeUnder divLe B ∧
          ¬ IsLatticeUnder (monDivLe I) B ∧
          ¬ IsLatticeUnder (scalarMonDivLe I) B) := by
  sorry

theorem exclusiveCoatom_isChain_of_realizable (K : Type u) [Field K]
    (L : Type v) [PartialOrder L] [OrderTop L] [Fintype L]
    (hL : IsRealizableLattice K L) :
    2 ≤ Fintype.card L ∧
    (∀ x : L, x < ⊤ → ∃ c : L, c ⋖ ⊤ ∧ x ≤ c) ∧
    (∀ c : L, c ⋖ ⊤ → IsChain (· ≤ ·) (exclusiveLower c)) := by
  sorry

theorem realizable_prod (K : Type u) [Field K]
    (L₁ L₂ : Type v) [PartialOrder L₁] [PartialOrder L₂] :
    (IsRealizableLattice K L₁ → IsRealizableLattice K L₂ → IsRealizableLattice K (L₁ × L₂)) ∧
    (IsUnitCoeffRealizableLattice K L₁ → IsUnitCoeffRealizableLattice K L₂ →
      IsUnitCoeffRealizableLattice K (L₁ × L₂)) := by
  sorry

theorem realizable_lattice_iff_of_card_le_six (K : Type u) [Field K]
    (L : Type v) [Lattice L] [Fintype L] (hcard : Fintype.card L ≤ 6) :
    (IsRealizableLattice K L ↔ 2 ≤ Fintype.card L ∧ ∃ (hbt : OrderTop L),
        ∀ c : L, @CovBy L _ c hbt.top → IsChain (· ≤ ·) (@exclusiveLower L _ hbt c)) ∧
    (IsUnitCoeffRealizableLattice K L ↔ IsRealizableLattice K L) := by
  sorry

theorem exists_realizable_orderDual_not_realizable (K : Type u) [Field K] :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Fintype L), Fintype.card L = 6 ∧
      IsUnitCoeffRealizableLattice K L ∧
      ¬ IsRealizableLattice K Lᵒᵈ := by
  sorry

theorem not_realizable_stacked_diamond (K : Type u) [Field K] :
    ∃ (instL : Lattice StackedDiamond) (instB : @BoundedOrder StackedDiamond instL.toLE)
      (instF : Fintype StackedDiamond),
      (∀ a b, @LE.le StackedDiamond instL.toLE a b ↔ stackedDiamondLe a b) ∧
      @Fintype.card StackedDiamond instF = 7 ∧
      (∀ c : StackedDiamond, @CovBy StackedDiamond instL.toLT c instB.toOrderTop.top →
        IsChain (@LE.le StackedDiamond instL.toLE)
          (@exclusiveLower StackedDiamond instL.toPartialOrder instB.toOrderTop c)) ∧
      ¬ @IsRealizableLattice K _ StackedDiamond instL.toPartialOrder := by
  sorry

theorem exists_realizable_more_atoms_than_coatoms (K : Type u) [Field K] :
    ∃ (L : Type) (instL : Lattice L) (instB : @BoundedOrder L instL.toLE) (instF : Fintype L),
      @Fintype.card L instF = 8 ∧
      @IsUnitCoeffRealizableLattice K _ L instL.toPartialOrder ∧
      ∃ (atoms coatoms : Finset L),
        (∀ a : L, a ∈ atoms ↔ @CovBy L instL.toLT instB.toOrderBot.bot a) ∧
        (∀ c : L, c ∈ coatoms ↔ @CovBy L instL.toLT c instB.toOrderTop.top) ∧
        atoms.card = 4 ∧ coatoms.card = 3 ∧ coatoms.card < atoms.card := by
  sorry

theorem exists_nonisomorphic_same_lattice_family (K : Type u) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    ∃ (I : Fin (m + 1) → Ideal (MvPolynomial (Fin (2 * m)) K))
      (B : (k : Fin (m + 1)) → Set (MvPolynomial (Fin (2 * m)) K ⧸ I k)),
      (∀ k, IsFrobeniusQuotient K (I k) ∧ IsUnitCoeffIdeal K (I k) ∧
        Module.finrank K (MvPolynomial (Fin (2 * m)) K ⧸ I k) = 6 ^ m ∧
        IsMonomialKBasis K (I k) (B k) ∧ IsLatticeUnder divLe (B k)) ∧
      (∀ j k, OrderIsoSet divLe (B j) divLe (B k)) ∧
      (∀ j k, Nonempty ((MvPolynomial (Fin (2 * m)) K ⧸ I j) ≃+*
        (MvPolynomial (Fin (2 * m)) K ⧸ I k)) → j = k) := by
  sorry

theorem sharp_determination_threshold_small_fields :
    (∀ (K : Type u) [Field K] {n₁ n₂ : ℕ}
      (I₁ : Ideal (MvPolynomial (Fin n₁) K)) (I₂ : Ideal (MvPolynomial (Fin n₂) K)),
      IsFrobeniusQuotient K I₁ → IsFrobeniusQuotient K I₂ →
      Module.finrank K (MvPolynomial (Fin n₁) K ⧸ I₁) ≤ 3 →
      Module.finrank K (MvPolynomial (Fin n₁) K ⧸ I₁) =
        Module.finrank K (MvPolynomial (Fin n₂) K ⧸ I₂) →
      Nonempty ((MvPolynomial (Fin n₁) K ⧸ I₁) ≃ₐ[K] (MvPolynomial (Fin n₂) K ⧸ I₂))) ∧
    (∃ (I₁ I₂ : Ideal (MvPolynomial (Fin 2) (ZMod 2)))
      (B₁ : Set (MvPolynomial (Fin 2) (ZMod 2) ⧸ I₁))
      (B₂ : Set (MvPolynomial (Fin 2) (ZMod 2) ⧸ I₂)),
      IsFrobeniusQuotient (ZMod 2) I₁ ∧ IsUnitCoeffIdeal (ZMod 2) I₁ ∧
      IsFrobeniusQuotient (ZMod 2) I₂ ∧ IsUnitCoeffIdeal (ZMod 2) I₂ ∧
      Module.finrank (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ I₁) = 4 ∧
      Module.finrank (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ I₂) = 4 ∧
      IsMonomialKBasis (ZMod 2) I₁ B₁ ∧ IsLatticeUnder divLe B₁ ∧
      IsMonomialKBasis (ZMod 2) I₂ B₂ ∧ IsLatticeUnder divLe B₂ ∧
      OrderIsoSet divLe B₁ divLe B₂ ∧
      IsEmpty ((MvPolynomial (Fin 2) (ZMod 2) ⧸ I₁) ≃+* (MvPolynomial (Fin 2) (ZMod 2) ⧸ I₂))) ∧
    (∃ (I₁ I₂ : Ideal (MvPolynomial (Fin 2) (ZMod 3)))
      (B₁ : Set (MvPolynomial (Fin 2) (ZMod 3) ⧸ I₁))
      (B₂ : Set (MvPolynomial (Fin 2) (ZMod 3) ⧸ I₂)),
      IsFrobeniusQuotient (ZMod 3) I₁ ∧ IsUnitCoeffIdeal (ZMod 3) I₁ ∧
      IsFrobeniusQuotient (ZMod 3) I₂ ∧ IsUnitCoeffIdeal (ZMod 3) I₂ ∧
      Module.finrank (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3) ⧸ I₁) = 4 ∧
      Module.finrank (ZMod 3) (MvPolynomial (Fin 2) (ZMod 3) ⧸ I₂) = 4 ∧
      IsMonomialKBasis (ZMod 3) I₁ B₁ ∧ IsLatticeUnder divLe B₁ ∧
      IsMonomialKBasis (ZMod 3) I₂ B₂ ∧ IsLatticeUnder divLe B₂ ∧
      OrderIsoSet divLe B₁ divLe B₂ ∧
      IsEmpty ((MvPolynomial (Fin 2) (ZMod 3) ⧸ I₁) ≃+* (MvPolynomial (Fin 2) (ZMod 3) ⧸ I₂))) := by
  sorry

end Mathoverflow377654
