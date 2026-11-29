import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Fermat factors in the class two modulo three

At large index the fixed odd core is coprime to the Fermat number, which is then
squarefree and supported on simple primes. Its residue modulo three forces an
odd number of factors in the class two. Each such factor consumes a copy of
three in the balance equation. Three or more force 27 to divide the fixed core.
The two remaining chain-count bounds are open.
-/

-- Credit: @DanielZhangyc
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace FermatSupport

theorem prime_dvd_gt_core {t c p : ℕ} (ht : max 1 c < t)
    (hp : p.Prime) (hd : p ∣ Nat.fermatNumber t) : c < p := by
  obtain ⟨k, hk⟩ := Nat.fermat_primeFactors_one_lt t p (by omega) hp hd
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hp.ne_one (by simpa [h] using hk)
  have hmul : 2 ^ (t + 2) ≤ k * 2 ^ (t + 2) := by
    simpa using Nat.mul_le_mul_right (2 ^ (t + 2)) hkpos
  have hpow := Nat.lt_two_pow_self (n := t + 2)
  omega

theorem coprime_core {t c : ℕ} (ht : max 1 c < t) (hc : 0 < c) :
    (Nat.fermatNumber t).Coprime c := by
  by_contra h
  obtain ⟨p, hp, hd, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge (Nat.le_of_dvd hc hpc)) (prime_dvd_gt_core ht hp hd)

/-- At indices above the fixed core, the Fermat number is supported on the simple primes. -/
theorem support_of_dvd_core_mul_prod {t c : ℕ} {S : Finset ℕ}
    (ht : max 1 c < t) (hc : 0 < c) (hS : ∀ p ∈ S, p.Prime)
    (hdiv : Nat.fermatNumber t ∣ c * ∏ p ∈ S, p) :
    (Nat.fermatNumber t).primeFactors ⊆ S ∧ Squarefree (Nat.fermatNumber t) := by
  have hprod := (coprime_core ht hc).dvd_of_dvd_mul_left hdiv
  have hsquare : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hS p hp).squarefree
    intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  refine ⟨?_, hsquare.squarefree_of_dvd hprod⟩
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have hd := (Nat.dvd_of_mem_primeFactors hp).trans hprod
  obtain ⟨q, hq, hpq⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
  have heq := (Nat.prime_dvd_prime_iff_eq prime (hS q hq)).mp hpq
  exact heq ▸ hq

end FermatSupport

namespace FermatParity

theorem odd_two_mod_three_prime_factor_count {n : ℕ}
    (hn : n % 3 = 2) (hsq : Squarefree n) :
    Odd ((n.primeFactors.filter (fun p => p % 3 = 2)).card) := by
  classical
  let S := n.primeFactors
  let P := S.filter (fun p => p % 3 = 2)
  let Q := S.filter (fun p => p % 3 = 1)
  have hclass : ∀ p ∈ S, p % 3 = 1 ∨ p % 3 = 2 := by
    intro p hp
    have hpdiv : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpnot3 : ¬ 3 ∣ p := by
      intro h
      have hn3 : 3 ∣ n := dvd_trans h hpdiv
      have hmod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hn3
      omega
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
    have hne : p % 3 ≠ 0 := by
      intro h
      exact hpnot3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hcover : S = P ∪ Q := by
    ext p
    simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases hclass p hp with h1 | h2
      · exact Or.inr ⟨hp, h1⟩
      · exact Or.inl ⟨hp, h2⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩)
      · exact hp
      · exact hp
  have hdisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [P, Q, Finset.mem_filter] at hp hq
    omega
  have htwo : (2 : ZMod 3) = -1 := by decide
  have hPprod : (∏ p ∈ P, (p : ZMod 3)) = (-1 : ZMod 3) ^ P.card := by
    calc
      (∏ p ∈ P, (p : ZMod 3)) = ∏ p ∈ P, (2 : ZMod 3) := by
        apply Finset.prod_congr rfl
        intro p hp
        simp only [P, Finset.mem_filter] at hp
        apply (ZMod.natCast_eq_natCast_iff p 2 3).2
        simp [Nat.ModEq, hp.2]
      _ = (-1 : ZMod 3) ^ P.card := by rw [htwo]; simp
  have hQprod : (∏ p ∈ Q, (p : ZMod 3)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    simp only [Q, Finset.mem_filter] at hp
    exact (ZMod.natCast_eq_natCast_iff p 1 3).2 (by simp [Nat.ModEq, hp.2])
  have hsplit : (∏ p ∈ S, (p : ZMod 3)) = (-1 : ZMod 3) ^ P.card := by
    calc
      (∏ p ∈ S, (p : ZMod 3)) = ∏ p ∈ P ∪ Q, (p : ZMod 3) := by rw [hcover]
      _ = (∏ p ∈ P, (p : ZMod 3)) * ∏ p ∈ Q, (p : ZMod 3) := Finset.prod_union hdisj
      _ = (-1 : ZMod 3) ^ P.card := by rw [hPprod, hQprod]; simp
  have hprodNat : (∏ p ∈ S, p) = n := by
    simpa [S] using Nat.prod_primeFactors_of_squarefree hsq
  have hprodZ : (n : ZMod 3) = ∏ p ∈ S, (p : ZMod 3) := by
    rw [← hprodNat]
    simp
  have hncast : (n : ZMod 3) = -1 := by
    calc
      (n : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff n 2 3).2 (by simp [Nat.ModEq, hn])
      _ = -1 := htwo
  have hpower : (-1 : ZMod 3) ^ P.card = -1 := by
    calc
      (-1 : ZMod 3) ^ P.card = ∏ p ∈ S, (p : ZMod 3) := hsplit.symm
      _ = (n : ZMod 3) := hprodZ.symm
      _ = -1 := hncast
  change Odd P.card
  by_contra hOdd
  have hEven : Even P.card := Nat.not_odd_iff_even.mp hOdd
  obtain ⟨k, hk⟩ := hEven
  rw [hk, pow_add, ← mul_pow] at hpower
  norm_num at hpower
  exact (by decide : (1 : ZMod 3) ≠ -1) hpower

end FermatParity

namespace FermatSaturation

theorem valuation_budget {a b c u U ℓ : ℕ} {S : Finset ℕ} (hb : b = 2 ^ a * c)
    (hc : c ≠ 0) (prime : ℓ.Prime) (hodd : ℓ ≠ 2) (hU : U ∣ u)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p)) :
    U.factorization ℓ + (∑ p ∈ S, (1 + p).factorization ℓ) ≤
      c.factorization ℓ + if ℓ ∈ S then 1 else 0 := by
  classical
  have hrep := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1.factorization_prime_prod hS ℓ
  have h2 : ¬ ℓ ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have h2fac := Nat.factorization_eq_zero_of_not_dvd h2
  have hpownot : ¬ ℓ ∣ 2 ^ a := fun h => h2 (prime.dvd_of_dvd_pow h)
  have hb0 : b ≠ 0 := hb ▸ mul_ne_zero (by positivity) hc
  have prod0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have shift0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have rhs0 : 2 * b * (∏ p ∈ S, p) ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hb0) prod0
  have u0 : u ≠ 0 := fun h => rhs0 (by rw [← hbal, h, zero_mul])
  have U0 : U ≠ 0 := fun h => u0 (Nat.zero_dvd.mp (h ▸ hU))
  have leftdiv := Nat.mul_dvd_mul hU (dvd_refl (∏ p ∈ S, (1 + p)))
  rw [hbal] at leftdiv
  have v := (Nat.factorization_le_iff_dvd (mul_ne_zero U0 shift0) rhs0).mpr leftdiv ℓ
  have hbval : b.factorization ℓ = c.factorization ℓ := by
    rw [hb, Nat.factorization_mul (by positivity) hc, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpownot, zero_add]
  rw [Nat.factorization_mul U0 shift0, Nat.factorization_mul (mul_ne_zero (by decide) hb0) prod0,
    Nat.factorization_mul (by decide) hb0] at v
  simp only [Finsupp.add_apply, h2fac, zero_add, hbval, hrep] at v
  rwa [Nat.factorization_prod_apply (fun p (_ : p ∈ S) => (by omega : 1 + p ≠ 0))] at v

end FermatSaturation

namespace FermatSaturation

/-- Distinct residue-two primes consume distinct copies of three through their shifts. -/
theorem residue_two_card_budget {a b c u U : ℕ} {S B : Finset ℕ}
    (hb : b = 2 ^ a * c) (hc : c ≠ 0) (hU : U ∣ u) (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p))
    (hsub : B ⊆ S) (hmod : ∀ p ∈ B, p % 3 = 2) :
    U.factorization 3 + B.card ≤ c.factorization 3 + if 3 ∈ S then 1 else 0 := by
  have hcount : B.card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
    calc
      B.card = ∑ _p ∈ B, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ B, (1 + p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hm := hmod p hp
        exact Nat.prime_three.factorization_pos_of_dvd (by omega) (by omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact (Nat.add_le_add_left hcount _).trans
    (valuation_budget hb hc Nat.prime_three (by decide) hU hS hbal)

/-- With three such primes, the support condition puts their entire cost on the fixed core. -/
theorem three_residue_two_force_core {a b c u U : ℕ} {S B : Finset ℕ}
    (hb : b = 2 ^ a * c) (hc : c ≠ 0) (hU : U ∣ u)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ b)
    (hbal : u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p))
    (hsub : B ⊆ S) (hmod : ∀ p ∈ B, p % 3 = 2) (hthree : 3 ≤ B.card) :
    U.factorization 3 + 3 ≤ c.factorization 3 ∧ 27 ∣ c := by
  have hbudget := residue_two_card_budget hb hc hU (fun p hp => (hS p hp).1) hbal hsub hmod
  have hout : 3 ∉ S := by
    intro hin
    have hnot : ¬ 3 ∣ c := fun hd => (hS 3 hin).2 (hb ▸ hd.mul_left _)
    rw [if_pos hin, Nat.factorization_eq_zero_of_not_dvd hnot] at hbudget
    omega
  rw [if_neg hout] at hbudget
  refine ⟨by omega, ?_⟩
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hc).mpr (by omega : 3 ≤ c.factorization 3)

end FermatSaturation

namespace FermatCompanion

theorem fermat_two_mod_three {t : ℕ} (ht : 0 < t) : Nat.fermatNumber t % 3 = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  unfold Nat.fermatNumber
  rw [pow_succ', pow_mul]
  change (4 ^ (2 ^ k) + 1) % 3 = 2
  have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  have hh := (h.pow (2^k)).add_right 1
  simpa [Nat.ModEq] using hh

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

/-- For large indices, an odd number of simple Fermat factors consume the 3-adic budget. -/
theorem large_index_classification {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (ht : max 1 c < a.factorization 2) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (bal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    let F := Nat.fermatNumber (a.factorization 2)
    let B := F.primeFactors.filter (fun p => p % 3 = 2)
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    Squarefree F ∧ F.primeFactors ⊆ S ∧ Odd B.card ∧
      U.factorization 3 + B.card ≤ c.factorization 3 + (if 3 ∈ S then 1 else 0) ∧
      (B.card = 1 ∨ (3 ≤ B.card ∧ U.factorization 3 + 3 ≤ c.factorization 3 ∧ 27 ∣ c)) := by
  let F := Nat.fermatNumber (a.factorization 2)
  let B := F.primeFactors.filter (fun p => p % 3 = 2)
  have hdiv := (fermat_dvd_seed ha).trans (seed_dvd_core_mul_S ha hc hS bal)
  obtain ⟨hp,hsq⟩ := FermatSupport.support_of_dvd_core_mul_prod ht hc.pos (fun p h => (hS p h).1) hdiv
  have hodd : Odd B.card := FermatParity.odd_two_mod_three_prime_factor_count
    (fermat_two_mod_three (t := a.factorization 2) (by omega)) hsq
  have hs : B ⊆ S := (Finset.filter_subset _ _).trans hp
  have hm (p : ℕ) (h : p ∈ B) : p % 3 = 2 := (Finset.mem_filter.mp h).2
  have hU : (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∣
      ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc]
    exact dvd_mul_left _ _
  have cost := FermatSaturation.residue_two_card_budget rfl hc.pos.ne' hU
    (fun p h => (hS p h).1) bal hs hm
  refine ⟨hsq, hp, hodd, cost, ?_⟩
  by_cases hone : B.card = 1
  · exact Or.inl hone
  · obtain ⟨k, hk⟩ := hodd
    have hthree : 3 ≤ B.card := by omega
    exact Or.inr ⟨hthree, FermatSaturation.three_residue_two_force_core rfl hc.pos.ne'
      hU hS bal hs hm hthree⟩

end FermatCompanion

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1 (mono_eligible mono_clean)

/-- Uniform count when exactly one simple Fermat factor is two modulo three. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      max 1 c < a.factorization 2 →
      let F := Nat.fermatNumber (a.factorization 2)
      let B := F.primeFactors.filter (fun p => p % 3 = 2)
      let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      Squarefree F → F.primeFactors ⊆ S → B.card = 1 →
      U.factorization 3 + 1 ≤ c.factorization 3 + (if 3 ∈ S then 1 else 0) →
      (S.filter (fun q =>
        let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c M < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c M < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        z.Prime ∧ z%15=1)).card ≤ K

/-- Uniform count when at least three simple Fermat factors are two modulo three. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      max 1 c < a.factorization 2 →
      let F := Nat.fermatNumber (a.factorization 2)
      let B := F.primeFactors.filter (fun p => p % 3 = 2)
      let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      Squarefree F → F.primeFactors ⊆ S → 3 ≤ B.card → Odd B.card →
      U.factorization 3 + 3 ≤ c.factorization 3 → 27 ∣ c →
      (S.filter (fun q =>
        let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c M < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c M < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        z.Prime ∧ z%15=1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro hOne hSeveral c hc hpower
  obtain ⟨M, K, one⟩ := hOne c hc hpower
  obtain ⟨N, J, several⟩ := hSeveral c hc hpower
  refine ⟨max M N, max (Nat.fermatNumber (max 1 c) + 1) (max K J), ?_⟩
  intro a S
  dsimp only
  intro ha hindex hcard hIcc hS bal
  let P (L q : ℕ) : Prop :=
    let h := (1+q)/2
    let z := ordCompl[2] (1+h)
    (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
      (∀ p∈h.primeFactors, max c L < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
        ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
    (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
      max c L < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
    z.Prime ∧ z%15=1
  change (S.filter (P (max M N))).card ≤ _
  have lower (L : ℕ) (hL : L ≤ max M N) :
      (S.filter (P (max M N))).card ≤ (S.filter (P L)).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqS, hroot, hclean, hz⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqS, mono_eligible hL hroot, mono_clean hL hclean, hz⟩
  by_cases ht : max 1 c < a.factorization 2
  · obtain ⟨sf, support, hodd, cost, hone | ⟨hthree, cost3, hc27⟩⟩ :=
      FermatCompanion.large_index_classification (by omega) hc ht hS bal
    · have cost1 := cost
      rw [hone] at cost1
      have hK := one a S ha hindex hcard hIcc hS bal ht sf support hone cost1
      exact ((lower M (le_max_left _ _)).trans hK).trans
        ((le_max_left K J).trans (le_max_right _ _))
    · have hJ := several a S ha hindex hcard hIcc hS bal ht sf support hthree hodd cost3 hc27
      exact ((lower N (le_max_right _ _)).trans hJ).trans
        ((le_max_right K J).trans (le_max_right _ _))
  · have hF : Nat.fermatNumber (a.factorization 2) ≤ Nat.fermatNumber (max 1 c) := by
      unfold Nat.fermatNumber
      gcongr <;> omega
    have small : S.filter (P (max M N)) ⊆ Finset.range (Nat.fermatNumber (max 1 c) + 1) := by
      intro q hq
      have hqF : q ∣ Nat.fermatNumber (a.factorization 2) := (Finset.mem_filter.mp hq).2.1.1
      have pos := lt_trans (by decide : 0 < 2) (Nat.two_lt_fermatNumber (a.factorization 2))
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd pos hqF).trans hF))
    have hsmall := Finset.card_le_card small
    rw [Finset.card_range] at hsmall
    exact hsmall.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
