import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1

/-! Sparse halves on the sixteen-vertex Vega graph. We construct witnesses
for the small-coordinate and large-atom regimes. Near a balanced pentagon we
reduce the search to explicit two-block inequalities. Elsewhere the remaining
problem has bounded integer data at each resolution. Compactness transfers
vanishing capacity and cost errors back to the original real problem. -/

-- Credit: @DanielZhangyc
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1

namespace VegaMantel

theorem bound {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x)
    (tri : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    2 * (∑ x, ∑ y, if R x y then w x * w y else 0) ≤ (∑ x, w x)^2 := by
  classical
  let d := fun x : V => ∑ y : V, if R x y then w y else 0
  obtain ⟨v, _, hm⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  let N := fun x : V => R v x
  let out := fun x : V => if N x then 0 else w x
  have hdeg (x : V) : d x ≤ d v := hm x (Finset.mem_univ _)
  have hout (x : V) : 0 ≤ out x := by dsimp [out]; split <;> simp_all
  have hsum : (∑ x, out x) + d v = ∑ x, w x := by
    unfold d
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by dsimp [out, N]; split <;> simp
  have hrow (x : V) : (∑ y, if R x y then out x * w y else 0) = out x * d x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hcol : (∑ x, ∑ y, if R x y then w x * out y else 0) =
      ∑ x, ∑ y, if R x y then out x * w y else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      by_cases h : R x y
      · simp [h, sym x y h, mul_comm]
      · have hyx : ¬ R y x := fun h' => h (sym y x h')
        simp [h, hyx]
  have hcover : (∑ x, ∑ y, if R x y then w x * w y else 0) ≤
      (∑ x, ∑ y, if R x y then out x * w y else 0) +
      (∑ x, ∑ y, if R x y then w x * out y else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases he : R x y
    · by_cases hx : R v x
      · have hy := tri v x y hx he
        simp [he, out, N, hx, hy]
      · simp only [if_pos he, out, N, if_neg hx, le_add_iff_nonneg_right]
        exact mul_nonneg (hw _) (hout _)
    · simp [he]
  have hmax : (∑ x, out x * d x) ≤ (∑ x, out x) * d v := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdeg x) (hout x)
  rw [hcol] at hcover
  simp_rw [hrow] at hcover
  nlinarith [sq_nonneg ((∑ x, out x) - d v), congrArg (fun t : ℝ => t^2) hsum]

end VegaMantel


namespace VegaHeavy

theorem isolated_fill {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (sym : ∀ x y, R x y → R y x) (irrefl : ∀ x, ¬ R x x)
    (mantel : ∀ u : V → ℝ, (∀ x, 0 ≤ u x) →
      2 * (∑ x, ∑ y, if R x y then u x * u y else 0) ≤ (∑ x, u x)^2)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (v : V) (hd : (∑ x, if R v x then w x else 0) ≤ 1 / 2)
    (hv : w v ≤ 1 / 2) (hsq : 25 * (1 / 2 - w v)^2 ≤ 2) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  classical
  let t := fun x : V => if x ≠ v ∧ ¬ R v x then w x else 0
  have ht0 (x : V) : 0 ≤ t x := by dsimp [t]; split <;> simp_all
  have htv : t v = 0 := by simp [t]
  have hm : (∑ x, t x) + (∑ x, if R v x then w x else 0) + w v = 1 := by
    calc
      _ = (∑ x, t x) + (∑ x, if R v x then w x else 0) +
            ∑ x, (if x = v then w v else 0) := by simp
      _ = ∑ x, w x := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x = v
        · subst x; simp [htv, irrefl]
        · by_cases e : R v x <;> simp [t, h, e]
      _ = 1 := h1
  let b : ℝ := 1 / 2 - w v
  have hb : 0 ≤ b := sub_nonneg.mpr hv
  have hbt : b ≤ ∑ x, t x := by dsimp [b]; linarith
  have hc0 : 0 ≤ b / (∑ x, t x) := div_nonneg hb (Finset.sum_nonneg fun x _ => ht0 x)
  have hc1 : b / (∑ x, t x) ≤ 1 := by
    by_cases hz : (∑ x, t x) = 0
    · simp [hz]
    · exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun x _ => ht0 x) (Ne.symm hz))).mpr hbt
  let u := fun x : V => (b / (∑ x, t x)) * t x
  have hu0 (x : V) : 0 ≤ u x := mul_nonneg hc0 (ht0 x)
  have hule (x : V) : u x ≤ w x := by
    calc
      u x ≤ 1 * t x := mul_le_mul_of_nonneg_right hc1 (ht0 x)
      _ ≤ w x := by dsimp [t]; split <;> simp [hw]
  have huv : u v = 0 := by simp [u, htv]
  have hue {x : V} (h : R v x) : u x = 0 := by simp [u, t, h]
  have husum : ∑ x, u x = b := by
    dsimp only [u]
    rw [← Finset.mul_sum]
    by_cases hz : (∑ x, t x) = 0
    · have : b = 0 := by linarith
      simp [this]
    · exact div_mul_cancel₀ _ hz
  let s := fun x : V => u x + if x = v then w v else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x = v
    · subst x; simp [s, huv, hw]
    · simpa [s, h] using And.intro (hu0 x) (hule x)
  · dsimp only [s]
    rw [Finset.sum_add_distrib, husum]
    simp [b]
  · have heq : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x, ∑ y, if R x y then u x * u y else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases e : R x y
      · by_cases hx : x = v
        · subst x
          have hy : y ≠ v := fun h => irrefl v (h ▸ e)
          simp [s, hy, hue e]
        · by_cases hy : y = v
          · subst y; simp [s, hx, hue (sym x v e)]
          · simp [s, hx, hy]
      · simp [e]
    rw [heq]
    have h := mantel u hu0
    rw [husum] at h
    dsimp [b] at h
    linarith

end VegaHeavy


/- Sparse halves for a cut with at most eight internal ordered edges per side. -/

namespace VegaSmall

theorem sparse_half_cap {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (side : V → Bool)
    (hc : ∀ b : Bool, ((Finset.univ : Finset (V × V)).filter
      (fun p => side p.1 = b ∧ side p.2 = b ∧ R p.1 p.2)).card ≤ 8)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z) (total : ∑ z, w z = 1)
    (cap : ∀ z, 200 * (w z)^2 ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  let r (b : Bool) (x : V) := if side x = b then w x else 0
  have total' : (∑ x, r false x) + (∑ x, r true x) = 1 := by
    rw [← Finset.sum_add_distrib, ← total]
    apply Finset.sum_congr rfl
    intro x _
    cases hx : side x <;> simp [r, hx]
  obtain ⟨b, hb⟩ : ∃ b, 1 / 2 ≤ ∑ x, r b x := by
    by_cases h : 1 / 2 ≤ ∑ x, r true x
    · exact ⟨true, h⟩
    · exact ⟨false, by linarith⟩
  let t : ℝ := (1/2) / (∑ x, r b x)
  have hm : 0 < ∑ x, r b x := by linarith
  have ht : 0 ≤ t := div_nonneg (by norm_num) hm.le
  have ht' : t ≤ 1 := (div_le_one hm).2 hb
  let s (x : V) := t * r b x
  have bound (x : V) : 0 ≤ s x ∧ s x ≤ w x := by
    by_cases h : side x = b
    · simpa [s, r, h] using And.intro (mul_nonneg ht (hw x)) (mul_le_of_le_one_left (hw x) ht')
    · simp [s, r, h, hw]
  refine ⟨s, bound, ?_, ?_⟩
  · change (∑ x, t * r b x) = 1/2
    rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hm.ne'
  · let E := (Finset.univ : Finset (V × V)).filter
        (fun p => side p.1 = b ∧ side p.2 = b ∧ R p.1 p.2)
    have esum : (∑ x, ∑ y, if R x y then s x * s y else 0) = ∑ p ∈ E, s p.1 * s p.2 := by
      dsimp only [E]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : side x = b <;> by_cases hy : side y = b <;> simp [s, r, hx, hy]
    have each (x y : V) : s x * s y ≤ 1 / 200 := by
      have hwprod : w x * w y ≤ 1 / 200 := by
        nlinarith [cap x, cap y, sq_nonneg (w x - w y)]
      exact (mul_le_mul (bound x).2 (bound y).2 (bound y).1 (hw x)).trans hwprod
    have hsum := Finset.sum_le_sum (s := E) (fun p _ => each p.1 p.2)
    have hcard : (E.card : ℝ) ≤ 8 := by exact_mod_cast hc b
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    rw [esum]
    linarith

end VegaSmall

-- SPDX-License-Identifier: Apache-2.0

namespace VegaLimit

open Filter
open scoped Topology

/-- Vanishing errors in the vertex bounds and edge cost yield an exact sparse half. -/
theorem exists_half_of_approximate {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ)
    (approx : ∀ n : ℕ, ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z + 1 / ((n : ℝ) + 1)) ∧
      (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 + 1 / ((n : ℝ) + 1)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  classical
  choose s bounds total cost using approx
  have in_box (n : ℕ) : s n ∈ Set.Icc (0 : V → ℝ) (fun z => w z + 1) := by
    have tolerance : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨fun z => (bounds n z).1, fun z => (bounds n z).2.trans (add_le_add le_rfl tolerance)⟩
  obtain ⟨limit, _, indices, monotone, converges⟩ := isCompact_Icc.tendsto_subseq in_box
  have coordinates (z : V) : Tendsto (fun n => s (indices n) z) atTop (𝓝 (limit z)) :=
    tendsto_pi_nhds.mp converges z
  have tolerance : Tendsto (fun n => 1 / ((indices n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp monotone.tendsto_atTop
  refine ⟨limit, fun z => ?_, ?_, ?_⟩
  · refine ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (coordinates z)
      (fun n => (bounds (indices n) z).1), ?_⟩
    have upper : Tendsto (fun n => w z + 1 / ((indices n : ℝ) + 1)) atTop (𝓝 (w z)) := by
      simpa only [add_zero] using tendsto_const_nhds.add tolerance
    exact le_of_tendsto_of_tendsto' (coordinates z) upper (fun n => (bounds (indices n) z).2)
  · have sum_converges : Tendsto (fun n => ∑ z, s (indices n) z) atTop (𝓝 (∑ z, limit z)) :=
      tendsto_finsetSum _ (fun z _ => coordinates z)
    have constant_sum : Tendsto (fun n => ∑ z, s (indices n) z) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [total] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop _)
    exact tendsto_nhds_unique sum_converges constant_sum
  · have cost_converges : Tendsto
        (fun n => 25 * ∑ x, ∑ y, if R x y then s (indices n) x * s (indices n) y else 0)
        atTop (𝓝 (25 * ∑ x, ∑ y, if R x y then limit x * limit y else 0)) := by
      apply tendsto_const_nhds.mul
      apply tendsto_finsetSum
      intro x _
      apply tendsto_finsetSum
      intro y _
      by_cases edge : R x y
      · simpa only [if_pos edge] using (coordinates x).mul (coordinates y)
      · simpa only [if_neg edge] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have upper : Tendsto (fun n => 1 + 1 / ((indices n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add tolerance
    exact le_of_tendsto_of_tendsto' cost_converges upper (fun n => cost (indices n))

end VegaLimit

-- SPDX-License-Identifier: Apache-2.0

namespace VegaBlocksInline

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_restrict (C : Finset V) (f : V → ℝ) :
    (∑ x, if x ∈ C then f x else 0) = ∑ x ∈ C, f x := by
  rw [← sum_filter]
  congr 1
  ext x
  simp

private theorem cross_scaled (R : V → V → Prop) [DecidableRel R] (w : V → ℝ)
    (C D : Finset V) (p q : ℝ) :
    (∑ x, ∑ y, if R x y then (if x ∈ C then p * w x else 0) *
      (if y ∈ D then q * w y else 0) else 0) =
      p * q * (∑ x ∈ C, ∑ y ∈ D, if R x y then w x * w y else 0) := by
  calc
    _ = ∑ x, if x ∈ C then
          ∑ y, if y ∈ D then (p * q) * (if R x y then w x * w y else 0) else 0
        else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ C
      · simp only [hx, if_true]
        apply sum_congr rfl
        intro y _
        by_cases hy : y ∈ D <;> by_cases he : R x y <;> simp [hy, he]
        ring
      · simp [hx]
    _ = _ := by simp_rw [sum_restrict, ← mul_sum]

/-- Fully take the first block and scale the second block to reach mass one half. -/
theorem exists_half_of_two_blocks
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A B : Finset V) (hAB : Disjoint A B) {a b : ℝ}
    (ha : (∑ x ∈ A, w x) = a) (hb : (∑ x ∈ B, w x) = b)
    (haHalf : a ≤ 1 / 2) (hHalf : 1 / 2 ≤ a + b) (hbPos : 0 < b)
    (hcost : let cross (C D : Finset V) : ℝ :=
        ∑ x ∈ C, ∑ y ∈ D, if R x y then w x * w y else 0
      25 * (b ^ 2 * cross A A + (1 / 2 - a) * b *
        (cross A B + cross B A) + (1 / 2 - a) ^ 2 * cross B B) ≤ b ^ 2) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  let cross (C D : Finset V) : ℝ :=
    ∑ x ∈ C, ∑ y ∈ D, if R x y then w x * w y else 0
  let t : ℝ := (1 / 2 - a) / b
  let u (x : V) := if x ∈ A then w x else 0
  let v (x : V) := if x ∈ B then t * w x else 0
  let s (x : V) := u x + v x
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr haHalf) hbPos.le
  have ht1 : t ≤ 1 := (div_le_one hbPos).2 (by linarith)
  have hA : (∑ x, u x) = a := (sum_restrict A w).trans ha
  have hB : (∑ x, v x) = t * b := by
    dsimp only [v]
    rw [sum_restrict, ← mul_sum, hb]
  have hnum : t * b = 1 / 2 - a := div_mul_cancel₀ _ hbPos.ne'
  have expansion (x y : V) : (if R x y then s x * s y else 0) =
      (if R x y then u x * u y else 0) + (if R x y then u x * v y else 0) +
      (if R x y then v x * u y else 0) + (if R x y then v x * v y else 0) := by
    dsimp only [s]
    split_ifs <;> ring
  have costExpansion : (∑ x, ∑ y, if R x y then s x * s y else 0) =
      cross A A + t * (cross A B + cross B A) + t ^ 2 * cross B B := by
    simp_rw [expansion, sum_add_distrib]
    rw [show (∑ x, ∑ y, if R x y then u x * u y else 0) = cross A A from
      by simpa only [u, one_mul] using cross_scaled R w A A 1 1]
    rw [show (∑ x, ∑ y, if R x y then u x * v y else 0) = t * cross A B from
      by simpa only [u, v, one_mul] using cross_scaled R w A B 1 t]
    rw [show (∑ x, ∑ y, if R x y then v x * u y else 0) = t * cross B A from
      by simpa only [u, v, one_mul, mul_one] using cross_scaled R w B A t 1]
    rw [show (∑ x, ∑ y, if R x y then v x * v y else 0) = t ^ 2 * cross B B from
      by simpa only [v, pow_two] using cross_scaled R w B B t t]
    ring
  refine ⟨s, fun x => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ A
    · simpa [s, u, v, hx, disjoint_left.mp hAB hx] using hw x
    · by_cases hy : x ∈ B
      · simpa [s, u, v, hx, hy] using
          And.intro (mul_nonneg ht0 (hw x)) (mul_le_of_le_one_left (hw x) ht1)
      · simp [s, u, v, hx, hy, hw x]
  · simp only [s, sum_add_distrib, hA, hB, hnum]
    ring
  · rw [costExpansion]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hbPos)).mp
    have clear : b ^ 2 * (25 * (cross A A + t * (cross A B + cross B A) +
        t ^ 2 * cross B B)) = 25 * (b ^ 2 * cross A A + (1 / 2 - a) * b *
        (cross A B + cross B A) + (1 / 2 - a) ^ 2 * cross B B) := by
      dsimp only [t]
      field_simp [hbPos.ne']
    rw [clear, mul_one]
    exact hcost

end VegaBlocksInline


/- Direct rescaling of the finite-coordinate integer certificate for a Vega graph. -/

namespace VegaGridLimitCase

theorem rescale {V : Type*} [Fintype V] (r : V → V → Bool) (n : ℕ) (hn : 0 < n)
    (w : V → ℝ) (a : V → Fin (2*n+1)) (low : ∀ x, ((a x).val : ℝ) ≤ 2*n*w x)
    (candidate : ∃ b : V → Fin (n+1), (∑ x, (b x).val) = n ∧
      (∀ x, (b x).val ≤ (a x).val+1) ∧
      25*(∑ x, ∑ y, if r x y then (b x).val*(b y).val else 0) ≤ 4*n^2+4*n) :
    ∃ s : V → ℝ, (∀ x, 0 ≤ s x ∧ s x ≤ w x + 1/n) ∧ (∑ x, s x) = 1/2 ∧
      25*(∑ x, ∑ y, if r x y then s x*s y else 0) ≤ 1+1/n := by
  obtain ⟨b, hsum, hcap, hcost⟩ := candidate
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : (0 : ℝ) < 2*n := by positivity
  let s (x : V) := ((b x).val : ℝ) / (2*n)
  refine ⟨s, fun x => ⟨by dsimp [s]; positivity, ?_⟩, ?_, ?_⟩
  · have hc : ((b x).val : ℝ) ≤ ((a x).val : ℝ) + 1 := by exact_mod_cast hcap x
    have sharp : s x ≤ w x + 1/(2*n) := by
      apply (div_le_iff₀ hD).2
      rw [add_mul, div_mul_cancel₀ _ hD.ne']
      linarith only [hc, low x]
    exact sharp.trans (add_le_add_right (one_div_le_one_div_of_le hn' (by linarith)) _)
  · dsimp only [s]
    rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
    field_simp
  · let Q : ℕ := ∑ x, ∑ y, if r x y then (b x).val*(b y).val else 0
    have energy : (∑ x, ∑ y, if r x y then s x*s y else 0) = (Q : ℝ) / (2*n)^2 := by
      dsimp only [Q]
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : r x y = true
      · simp only [h, if_true, s, Nat.cast_mul, pow_two, div_mul_div_comm]
      · simp [h]
    change 25 * Q ≤ 4*n^2+4*n at hcost
    rw [energy, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hD)]
    calc
      25 * (Q : ℝ) ≤ 4*(n:ℝ)^2 + 4*n := by exact_mod_cast hcost
      _ = (1 + 1/(n:ℝ)) * (2*n)^2 := by field_simp; ring

end VegaGridLimitCase

open scoped Classical

/-- Close to a balanced pentagon, test the five two-block candidates.
The full block consists of two nonconsecutive classes; part of a third class
is used to make up the missing mass. The displayed inequality is a polynomial
in block masses and ordered edge sums, with no choice of real half-weights.
This is the local stability approach of Norin and Yepremyan, specialized to
an induced pentagon whose five atoms each have weight at least 79/400. -/
def H1 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  ∀ (r : V → V → Bool), (∀ x y, r x y = r y x) →
    (∀ x y z, r x y → r y z → ¬ r x z) →
    ∀ (c : Fin 5 → V), Function.Injective c →
    (∀ i j, r (c i) (c j) ↔ i = j+1 ∨ j = i+1) →
    ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → (∑ x, w x) = 1 → (∀ i, 79/400 ≤ w (c i)) →
    ∃ (f : V → Fin 5) (i : Fin 5), (∀ j, f (c j) = j) ∧
      let A := Finset.univ.filter (fun x => f x = i ∨ f x = i+2)
      let B := Finset.univ.filter (fun x => f x = i+3)
      let a := ∑ x ∈ A, w x
      let b := ∑ x ∈ B, w x
      let g := 1/2-a
      let E := fun P T : Finset V => ∑ x ∈ P, ∑ y ∈ T, if r x y then w x*w y else 0
      a ≤ 1/2 ∧ 1/2 ≤ a+b ∧ 0 < b ∧
        25*(b^2*E A A + g*b*(E A B + E B A) + g^2*E B B) ≤ b^2

/-- Away from covered pentagons, certify a finite integer problem at each
of an unbounded set of resolutions. Both the capacity vectors and candidate
halves have finite types. The one-unit allowance in each coordinate and the
linear error in the edge sum disappear when rescaled. -/
def H2 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let r : V → V → Bool := fun x y => match x, y with
    | .inl p, .inl q => decide ((q.val+8-p.val)%8 ∈ ([3,4,5] : List ℕ))
    | .inl p, .inr t | .inr t, .inl p => decide (t.val < 6 ∧ p.val/3 = t.val%3)
    | .inr p, .inr q =>
      let a := min p.val q.val
      let b := max p.val q.val
      if b < 6 then decide (b=a+1 ∨ (a=0 ∧ b=5))
      else if a < 6 then decide (a%2=b%2) else decide (a≠b)
  ∀ k : ℕ, ∃ n : ℕ, k+1 ≤ n ∧ ∀ a : V → Fin (2*n+1),
    (∑ x, (a x).val) ≤ 2*n → 2*n ≤ (∑ x, (a x).val)+16 →
    (∀ x, 50*(a x).val < 22*n) →
    (∃ x, (2*n)^2 < 200*((a x).val+1)^2) →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ r x y) → 5*(∑ x ∈ I, (a x).val) < 4*n) →
    (∀ c : Fin 5 → V, Function.Injective c →
      (∀ i j, r (c i) (c j) ↔ i = j+1 ∨ j = i+1) →
      ∃ i, 400*(a (c i)).val < 158*n) →
    ∃ b : V → Fin (n+1), (∑ x, (b x).val) = n ∧ (∀ x, (b x).val ≤ (a x).val+1) ∧
      25*(∑ x, ∑ y, if r x y then (b x).val*(b y).val else 0) ≤ 4*n^2+4*n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro localCase grids
  unfold OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1
  intro raw w hw total _ _ _ _ _ _ independent
  let V := Fin 8 ⊕ Fin 8
  let r : V → V → Bool := fun x y => match x, y with
    | .inl p, .inl q => decide ((q.val+8-p.val)%8 ∈ ([3,4,5] : List ℕ))
    | .inl p, .inr t | .inr t, .inl p => decide (t.val < 6 ∧ p.val/3 = t.val%3)
    | .inr p, .inr q =>
      let a := min p.val q.val
      let b := max p.val q.val
      if b < 6 then decide (b=a+1 ∨ (a=0 ∧ b=5))
      else if a < 6 then decide (a%2=b%2) else decide (a≠b)
  have agrees : ∀ x y, r x y ↔ raw x y := by
    let (x y : V) : Decidable (raw x y) := by
      cases x <;> cases y <;> dsimp only [raw] <;> infer_instance
    decide
  have sym : ∀ x y, r x y = r y x := by decide
  have sym' (x y : V) (h : r x y) : r y x := (sym x y) ▸ h
  have tri : ∀ x y z, r x y → r y z → ¬ r x z := by
    intro x y z hxy hyz hxz
    have h1 := (agrees x y).mp hxy
    have h2 := (agrees y z).mp hyz
    have h3 := (agrees x z).mp hxz
    apply OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.vega_adj_tf 3 (by decide) x y z
    · cases x <;> cases y <;> exact h1
    · cases y <;> cases z <;> exact h2
    · cases x <;> cases z <;> exact h3
  have irr (x : V) : ¬ r x x := fun h => tri x x x h h h
  have iw (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ r x y) :
      (∑ x ∈ I, w x) < 2/5 :=
    independent I fun x hx y hy h => hI x hx y hy ((agrees x y).mpr h)
  suffices answer : ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1/2 ∧
      25*(∑ x, ∑ y, if r x y then s x*s y else 0) ≤ 1 by
    obtain ⟨s, h0, h1, hQ⟩ := answer
    refine ⟨s, h0, h1, ?_⟩
    convert hQ using 2
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      if_congr (agrees x y).symm rfl rfl
  by_cases cap : ∀ x, 200*(w x)^2 ≤ 1
  · let side : V → Bool := fun x => match x with
      | .inl p => decide (p.val < 3 ∨ p.val = 7)
      | .inr t => decide (t.val = 1 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 6)
    exact VegaSmall.sparse_half_cap (fun x y => r x y) side (by decide) w hw total cap
  by_cases heavy : ∃ v, 11/50 ≤ w v
  · obtain ⟨v, hv⟩ := heavy
    have one := iw {v} (by simpa using irr v)
    simp only [Finset.sum_singleton] at one
    let N := Finset.univ.filter fun x => r v x = true
    have nb := iw N (by
      intro x hx y hy
      exact tri x v y (sym' v x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2)
    have hd : (∑ x, if r v x then w x else 0) < 2/5 := by
      simpa only [N, Finset.sum_filter] using nb
    apply VegaHeavy.isolated_fill (fun x y => r x y) sym' irr
      (VegaMantel.bound (fun x y => r x y) sym' tri) w hw total v (by linarith) (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ w v-11/50 by linarith) (show 0 ≤ 39/50-w v by linarith)]
  let cycle := fun c : Fin 5 → V =>
    Function.Injective c ∧ ∀ i j, r (c i) (c j) ↔ i=j+1 ∨ j=i+1
  by_cases near : ∃ c, cycle c ∧ ∀ i, 79/400 ≤ w (c i)
  · obtain ⟨c, ⟨hc, hedges⟩, hmass⟩ := near
    obtain ⟨f, i, _, ha, hab, hb, estimate⟩ :=
      localCase r sym tri c hc hedges w hw total hmass
    let A := Finset.univ.filter (fun x => f x = i ∨ f x = i+2)
    let B := Finset.univ.filter (fun x => f x = i+3)
    have distinct : ∀ j : Fin 5, j ≠ j+3 ∧ j+2 ≠ j+3 := by decide
    have disj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact hx'.elim (fun h => (distinct i).1 (h.symm.trans hy'))
        (fun h => (distinct i).2 (h.symm.trans hy'))
    exact VegaBlocksInline.exists_half_of_two_blocks (fun x y => r x y) w hw A B disj rfl rfl ha hab hb estimate
  apply VegaLimit.exists_half_of_approximate (fun x y => r x y) w
  intro k
  obtain ⟨n, hkn, test⟩ := grids k
  have hn : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a0 := fun x : V => ⌊(2*(n:ℝ))*w x⌋₊
  have low (x : V) : (a0 x : ℝ) ≤ 2*n*w x := Nat.floor_le (mul_nonneg (by positivity) (hw x))
  have high (x : V) : 2*(n:ℝ)*w x < (a0 x : ℝ)+1 := Nat.lt_floor_add_one _
  have scaled : (∑ x, 2*(n:ℝ)*w x) = 2*n := by rw [← Finset.mul_sum, total, mul_one]
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun x _ => low x)
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun x _ => (high x).le)
  rw [scaled] at lower upper
  have card : Fintype.card V = 16 := by decide
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card] at upper
  norm_num at upper
  have lower' : (∑ x, a0 x) ≤ 2*n := by exact_mod_cast lower
  let a : V → Fin (2*n+1) := fun x =>
    ⟨a0 x, Nat.lt_succ_of_le ((Finset.single_le_sum (fun y _ => Nat.zero_le (a0 y))
      (Finset.mem_univ x)).trans lower')⟩
  apply (VegaGridLimitCase.rescale r n hn w a low (test a lower' (by exact_mod_cast upper) ?_ ?_ ?_ ?_)).imp
  · intro s hs
    have tol : 1/(n:ℝ) ≤ 1/((k:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hkn
    exact ⟨fun x => ⟨(hs.1 x).1, (hs.1 x).2.trans (add_le_add le_rfl tol)⟩,
      hs.2.1, hs.2.2.trans (add_le_add le_rfl tol)⟩
  · intro x
    have hx : w x < 11/50 := lt_of_not_ge fun h => heavy ⟨x,h⟩
    have h := mul_lt_mul_of_pos_left hx (show 0 < 2*(n:ℝ) by positivity)
    change 50*a0 x < 22*n
    exact_mod_cast (show 50*(a0 x:ℝ) < 22*n by linarith [low x])
  · push Not at cap
    obtain ⟨x, hx⟩ := cap
    refine ⟨x, ?_⟩
    have hscale := mul_lt_mul_of_pos_left hx (sq_pos_of_pos (show 0 < 2*(n:ℝ) by positivity))
    have hpow := pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ)*w x from mul_nonneg (by positivity) (hw x))
      (high x).le 2
    change (2*n)^2 < 200*(a0 x+1)^2
    exact_mod_cast (show (2*(n:ℝ))^2 < 200*((a0 x:ℝ)+1)^2 by nlinarith only [hscale, hpow])
  · intro I hI
    have ih := mul_lt_mul_of_pos_left (iw I hI) (show 0 < 2*(n:ℝ) by positivity)
    have sl := Finset.sum_le_sum (s := I) (fun x _ => low x)
    rw [← Finset.mul_sum] at sl
    change 5*(∑ x ∈ I, a0 x) < 4*n
    exact_mod_cast (show 5*(∑ x ∈ I, (a0 x:ℝ)) < 4*n by linarith)
  · intro c hc he
    have no : ¬ ∀ i, 79/400 ≤ w (c i) := fun h => near ⟨c, ⟨hc, he⟩, h⟩
    push Not at no
    obtain ⟨i, hi⟩ := no
    refine ⟨i, ?_⟩
    have h := mul_lt_mul_of_pos_left hi (show 0 < 2*(n:ℝ) by positivity)
    change 400*a0 (c i) < 158*n
    exact_mod_cast (show 400*(a0 (c i):ℝ) < 158*n by linarith [low (c i)])

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1
