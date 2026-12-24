/-
The catalogue definition and goals are from the Formal Conjectures Authors (2026).
The local Vinogradov notation is from the Formal Conjectures Authors (2025).
Both are used under Apache-2.0. See LICENSE-Apache-2.0.
The two input proofs and the quantitative estimates are due to Star Fleet Math.
-/
import Research.Basic

open Nat Filter Finset
open scoped Asymptotics Topology Nat

namespace Review394

local notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

noncomputable def t (k n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ ∏ i ∈ range k, (m + i) }

theorem t_eq (k n : ℕ) : t k n = Research.t k n := rfl

theorem sum_eq (k : ℕ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (t k n : ℝ)) = Research.Tsum k x := rfl

/-- Part I with real cutoffs. The catalogue notation instead selects natural cutoffs. -/
theorem first_real :
    ∃ c > (0 : ℝ), (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
      (t 2 n : ℝ)) =O[atTop] (fun x ↦ x ^ 2 / (Real.log x) ^ c) := by
  exact Research.erdos394_first_question_proved

theorem erdos_394.parts.i :
    ∃ c > (0 : ℝ), (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
    (t 2 n : ℝ)) ≪ (fun x ↦ x ^ 2 / (Real.log x) ^ c) := by
  obtain ⟨c, hc, h⟩ := first_real
  refine ⟨c, hc, ?_⟩
  simpa [Function.comp_def] using
    h.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))

theorem erdos_394.parts.ii :
    ∀ k ≥ 2, (fun (x : ℝ) ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
    (t (k + 1) n : ℝ)) =o[atTop]
    (fun (x : ℝ) ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
    (t k n : ℝ)) := by
  exact Research.erdos394_second_target_proved

/-- The factor on the authors' grid, evaluated at the real cutoff. -/
noncomputable def height (x : ℝ) : ℝ := Nat.log 2 (Nat.log 16 ⌊x⌋₊)

/-- Express the authors' adjacent inequality directly on the real line. -/
theorem adjacent (k : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ x : ℝ in atTop, height x * Research.Tsum (k + 1) x ≤ 3 * Research.Tsum k x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Research.eventually_dense_adjacent_three_mul_bound_uniform k hk)
  filter_upwards [eventually_ge_atTop ((16 ^ N : ℕ) : ℝ)] with x hx
  have hm : 16 ^ N ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hp : 0 < ⌊x⌋₊ := (pow_pos (by norm_num) N).trans_le hm
  exact hN (Nat.log 16 ⌊x⌋₊) (Nat.le_log_of_pow_le (by norm_num) hm) ⌊x⌋₊
    (Nat.pow_log_le_self 16 hp.ne') (Nat.lt_pow_succ_log_self (by norm_num) ⌊x⌋₊).le

/-- Iterate through any fixed number of steps before discarding the quantitative gain. -/
theorem fixed_steps (k d : ℕ) (hk : 2 ≤ k) :
    ∀ᶠ x : ℝ in atTop,
      height x ^ d * Research.Tsum (k + d) x ≤ 3 ^ d * Research.Tsum k x := by
  induction d with
  | zero => simp
  | succ d ih =>
    filter_upwards [ih, adjacent (k + d) (hk.trans (Nat.le_add_right k d))] with x h₁ h₂
    have hh : 0 ≤ height x := Nat.cast_nonneg _
    calc
      _ = height x ^ d * (height x * Research.Tsum (k + d + 1) x) := by
        rw [pow_succ, mul_assoc, Nat.add_assoc]
      _ ≤ height x ^ d * (3 * Research.Tsum (k + d) x) :=
        mul_le_mul_of_nonneg_left h₂ (pow_nonneg hh d)
      _ = 3 * (height x ^ d * Research.Tsum (k + d) x) := by ring
      _ ≤ 3 * (3 ^ d * Research.Tsum k x) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = _ := by ring

/-- One explicit estimate combining the savings from both questions. -/
theorem combined (d : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      height x ^ d * (∑ n ∈ Icc 1 ⌊x⌋₊, (t (2 + d) n : ℝ)) ≤
        3 ^ d * (7680 * x ^ 2 * Real.exp (-Real.log (Real.log x) / 2048)) := by
  filter_upwards [fixed_steps 2 d le_rfl, Research.eventually_Tsum_two_log_saving]
    with x h₁ h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

-- Each changed declaration must be rejected when supplied with exactly the original proof.
example : True := by
  fail_if_success
    have _changed : ∃ c > (1 : ℝ), (fun x ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
      (t 2 n : ℝ)) ≪ (fun x ↦ x ^ 2 / (Real.log x) ^ c) := erdos_394.parts.i
  fail_if_success
    have _changed : ∀ k ≥ 1, (fun (x : ℝ) ↦ ∑ n ∈ Icc 1 ⌊x⌋₊,
      (t (k + 1) n : ℝ)) =o[atTop]
      (fun (x : ℝ) ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, (t k n : ℝ)) := erdos_394.parts.ii
  fail_if_success
    have _changed : ∀ d : ℕ, ∀ᶠ x : ℝ in atTop,
      height x ^ d * (∑ n ∈ Icc 1 ⌊x⌋₊, (t (2 + d) n : ℝ)) ≤
        2 ^ d * (7680 * x ^ 2 * Real.exp (-Real.log (Real.log x) / 2048)) := combined
  trivial

end Review394

#print axioms Research.erdos394_first_question_proved
#print axioms Research.erdos394_second_target_proved
#print axioms Research.eventually_dense_adjacent_three_mul_bound_uniform
#print axioms Research.eventually_Tsum_two_log_saving
#print axioms Review394.t_eq
#print axioms Review394.sum_eq
#print axioms Review394.first_real
#print axioms Review394.erdos_394.parts.i
#print axioms Review394.erdos_394.parts.ii
#print axioms Review394.adjacent
#print axioms Review394.fixed_steps
#print axioms Review394.combined
