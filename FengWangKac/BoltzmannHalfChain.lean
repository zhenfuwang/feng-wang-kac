import FengWangKac.SharpLocalCurvature

/-! # Averaging convex block entropy increments up to half the particle count -/

noncomputable section
open Finset

namespace FengWangKac.Boltzmann

variable {n j k m : ℕ} {D : ℕ → ℝ} {H : ℝ}

def blockStep (D : ℕ → ℝ) (j : ℕ) := D (j+1) - D j
def halfMean (n : ℕ) (H : ℕ → ℝ) := ((n / 2 : ℕ) : ℝ)⁻¹ * ∑ j ∈ range (n/2), H j

structure ConvexChain (D : ℕ → ℝ) (n : ℕ) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  initial : 0 ≤ blockStep D 0
  positive : ∀ j, j ≤ n → 0 ≤ D j
  upper : D n ≤ n * H
  convex : ∀ j, j + 2 ≤ n → 0 ≤ D (j+2) - 2 * D (j+1) + D j

theorem halfMean_le {g : ℕ → ℝ} (hn : 2 ≤ n) (hg : ∀ j, j < n/2 → g j ≤ H) :
    halfMean n g ≤ H := by
  have hm : 0 < ((n/2 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [halfMean,inv_mul_le_iff₀ hm]
  simpa using (sum_le_sum (s := range (n/2)) fun j hj => hg j (mem_range.mp hj))

namespace ConvexChain

theorem steps (h : ConvexChain D n H) (hjk : j ≤ k) (hk : k < n) :
    blockStep D j ≤ blockStep D k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hc := h.convex k hk
    apply (ih (by omega)).trans
    unfold blockStep
    linarith only [hc]

theorem remaining (h : ConvexChain D n H) (hm : m ≤ j) (hj : j ≤ n) :
    ((j:ℝ)-m) * blockStep D m ≤ D j - D m := by
  induction j, hm using Nat.le_induction with
  | base => simp
  | succ j h₁ ih =>
    have hs := h.steps h₁ hj
    change blockStep D m ≤ D (j+1) - D j at hs
    push_cast
    linarith only [ih (by omega),hs]

theorem half_step (h : ConvexChain D n H) (hn : 2 ≤ n) :
    blockStep D (n/2) ≤ 2 * H := by
  have hm : 2 * ((n/2 : ℕ):ℝ) ≤ n := by exact_mod_cast (show 2 * (n/2) ≤ n by omega)
  have hp : 0 < (n:ℝ) := by positivity
  have he : n / 2 ≤ n := by omega
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < (n:ℝ) - ((n/2 : ℕ):ℝ))).mp
  refine (h.remaining he le_rfl).trans ?_
  linarith only [h.positive _ he,h.upper,mul_le_mul_of_nonneg_right hm h.nonneg]

theorem information (h : ConvexChain D n H) (hn : 2 ≤ n) :
    halfMean n (fun j => D (j+2) - 2 * D (j+1) + D j) ≤ 6 * H / n := by
  have hm : 0 < ((n/2 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < (n:ℝ) := by positivity
  have he (j : ℕ) : D (j+2) - 2 * D (j+1) + D j = blockStep D (j+1) - blockStep D j := by
    unfold blockStep
    ring
  have h₃ : (n:ℝ) ≤ 3 * ((n/2 : ℕ):ℝ) := by exact_mod_cast (show n ≤ 3 * (n/2) by omega)
  simp only [halfMean,he,sum_range_sub]
  rw [inv_mul_le_iff₀ hm,← mul_div_assoc,le_div_iff₀ hp]
  have hh : blockStep D (n/2) - blockStep D 0 ≤ 2 * H :=
    (sub_le_self _ h.initial).trans (h.half_step hn)
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_right h₃ h.nonneg]

theorem pair (h : ConvexChain D n H) (hn : 2 ≤ n) :
    halfMean n (fun j => D (j+2) - D j) ≤ 4 * H := by
  apply halfMean_le hn
  intro j hj
  have h₁ := (h.steps (show j ≤ n/2 by omega) (by omega)).trans (h.half_step hn)
  have h₂ := (h.steps (show j+1 ≤ n/2 by omega) (by omega)).trans (h.half_step hn)
  unfold blockStep at h₁ h₂
  linarith only [h₁,h₂]

theorem single (h : ConvexChain D n H) (hn : 2 ≤ n) :
    halfMean n (fun j => D (j+1) - D j) ≤ 2 * H :=
  halfMean_le hn fun j hj => (h.steps hj.le (by omega)).trans (h.half_step hn)

end ConvexChain
end FengWangKac.Boltzmann
