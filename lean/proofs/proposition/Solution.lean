import Target
import Mathlib.Tactic

open Finset

theorem ramsey_ball_pair {N : ℕ} {T : Fin N → Fin N → Prop} (hT : ramseyIsTournament T)
    (χ : Fin N → Fin N → ℝ) (s : Fin N → ℝ) (y : Fin N)
    (hχ : ∀ x z, χ x z = by classical exact if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0)
    (hs : ∀ z, s z = by classical exact if T y z then 1 else -1) (x z : Fin N) :
    (1 + s x * s z) / 2 - (if x = z then 1 else 0) ≤ χ x z + χ z x := by
  classical
  rw [hχ, hχ, hs, hs]
  by_cases hxz : x = z
  · subst hxz
    by_cases h1 : T y x <;> by_cases h2 : T x x <;> simp [h1, h2]
  · have h := hT.2 x z hxz
    by_cases h1 : T y x <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;>
      by_cases h4 : T z x <;> simp_all

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro N T hT L hL p hp hcap y ρ hρ
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin N → Fin N → ℝ, ∀ x z, χ x z =
    if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℝ, ∀ z, s z = if T y z then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hχ0 : ∀ x z, 0 ≤ χ x z := fun x z => by
    rw [hχ]
    split_ifs <;> norm_num
  obtain ⟨B, hB⟩ : ∃ B, B = ramseyBall T p y ρ := ⟨_, rfl⟩
  rw [← hB]
  have hdist : ∀ x ∈ B, ∑ z ∈ B, p z * χ x z ≤ ρ := by
    intro x hx
    have hx' : ramseyDistance T p x y ≤ ρ := by
      rw [hB] at hx
      simpa [ramseyBall] using hx
    refine le_trans ?_ hx'
    have e : ramseyDistance T p x y = ∑ z, p z * χ x z := by
      simp only [ramseyDistance, ramseyWeightOf, hχ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => mul_nonneg (hp0 z) (hχ0 x z)
  obtain ⟨W, hW⟩ : ∃ W, W = B.sum p := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun z _ => hp0 z
  have hS : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z ≤ ρ * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hdist x hx) (hp0 x)
    rw [Finset.mul_sum] at h
    calc ∑ z ∈ B, p x * p z * χ x z = ∑ z ∈ B, p x * (p z * χ x z) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ p x * ρ := h
      _ = ρ * p x := by ring
  have hswap : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x = ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hlow : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) ≤
      ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 x) (hp0 z))
    exact ramsey_ball_pair hT χ s y (fun x z => by rw [hχ]) (fun z => by rw [hs]) x z
  have hright : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) ≤ 2 * (ρ * W) := by
    have e : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) =
        ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z + ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e, hswap]
    linarith
  have hleft : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
      (W ^ 2 + (∑ x ∈ B, p x * s x) ^ 2) / 2 - ∑ x ∈ B, p x ^ 2 := by
    have e1 : ∀ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
        p x * W / 2 + p x * s x * (∑ z ∈ B, p z * s z) / 2 - p x ^ 2 := by
      intro x hx
      have e2 : ∀ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
          p x / 2 * p z + p x * s x / 2 * (p z * s z) - (if x = z then p x * p z else 0) := by
        intro z _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hx, ← hW]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← hW]
    ring
  have hsq : ∑ x ∈ B, p x ^ 2 ≤ 1 / L * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hcap x) (hp0 x)
  have hfin : W ^ 2 / 2 ≤ W * (2 * ρ + 1 / L) := by
    have := sq_nonneg (∑ x ∈ B, p x * s x)
    nlinarith [hlow, hright, hleft, hsq]
  have e3 : 2 / L = 2 * (1 / L) := by ring
  have hL' : 0 < 1 / L := by positivity
  rcases hW0.eq_or_lt with h | h
  · rw [← h, e3]
    positivity
  · rw [e3]
    nlinarith
