import FengWangKac.BoltzmannConditionalProduction

/-! # Averaging an affine upper bound without measurable choices of pair densities -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin m} {W : Rate} {e : Fin j ⊕ Fin m ≃ Fin n} {L : ℝ}
variable {A B C D s u : ℝ}

def AffineTrial (W : Rate) (f : Velocity → ℝ) (A B C D : ℝ) : Prop :=
  ∀ {r : ℕ} (hr : 2 ≤ r) (Q : Configuration r → ℝ), ExchangeableDensity Q →
    EntropyPair Q (tensorDensity f) → TrialTerms W Q f hr →
    trial W f r Q ≤ A * blockD Q f 1 + B * blockD Q f 2 + C * pairExcess Q f + D

theorem LogProduction.affine_section {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (ha : AffineTrial W f A B C D) (hj : j < n/2) :
    2 * production W F f k ≤
      A * conditionalMean F (fun _ Q => blockD Q f 1) j +
      B * conditionalMean F (fun _ Q => blockD Q f 2) j +
      C * conditionalMean F (fun _ Q => pairExcess Q f) j + D := by
  have hx : j ≤ n := by omega
  have hm : 2 ≤ n-j := by omega
  obtain ⟨hi,ht,hq⟩ := hg.conditional_trial he hF hf hn hx hm
  have h₁ := (conditional_block he hF hf hx (by omega : j+1 ≤ n)).1
  have h₂ := (conditional_block he hF hf hx (by omega : j+2 ≤ n)).1
  have h₃ := (conditional_excess he hF hf hx (by omega)).1
  have hp := hF.marginal hf hx
  have h₄ := hp.integrable_left.mul_const D
  have hb := ((h₁.const_mul A).add'' (h₂.const_mul B)).add'' (h₃.const_mul C)
  rw [← ht]
  unfold conditionalMean
  simp only [dif_pos hx]
  refine (integral_mono_ae hi (hb.add'' h₄) ?_).trans_eq ?_
  · filter_upwards [conditional_law he hF hf hx,hq] with x hw hv
    rcases hw.1.eq_or_lt with hz|h
    · simp only [← hz,zero_mul,mul_zero,add_zero,le_refl]
    have hh := mul_le_mul_of_nonneg_left
      (ha hm _ hw.2.1 (hw.2.2 h) (hv h)) h.le
    simpa only [mul_add,mul_left_comm (marginalDensity hx F x) A,
      mul_left_comm (marginalDensity hx F x) B,mul_left_comm (marginalDensity hx F x) C] using hh
  rw [integral_add hb h₄,integral_add ((h₁.const_mul A).add'' (h₂.const_mul B)) (h₃.const_mul C),
    integral_add (h₁.const_mul A) (h₂.const_mul B),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_mul_const,hp.mass,one_mul]

theorem halfMean_affine {x y z : ℕ → ℝ} (hn : 2 ≤ n)
    (h : ∀ j, j < n/2 → u ≤ A * x j + B * y j + C * z j + D) :
    u ≤ A * halfMean n x + B * halfMean n y + C * halfMean n z + D := by
  have hm : 0 < ((n/2 : ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hh := Finset.sum_le_sum (s := Finset.range (n/2))
    (fun j hj => h j (Finset.mem_range.mp hj))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at hh
  unfold halfMean
  apply (mul_le_mul_iff_right₀ hm).mp
  refine hh.trans_eq ?_
  simp only [mul_add,mul_left_comm ((n/2 : ℕ):ℝ) A,mul_left_comm ((n/2 : ℕ):ℝ) B,
    mul_left_comm ((n/2 : ℕ):ℝ) C,mul_inv_cancel_left₀ hm.ne']

theorem LogProduction.affine {k : Fin n} (hg : LogProduction W F f k)
    (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (ha : AffineTrial W f A B C D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    let H := normalizedEntropy F (tensorDensity f)
    2 * production W F f k ≤ A * (2*H) + B * (4*H) + C * (6*H/n) + D := by
  obtain ⟨hi,h₂,h₁⟩ := entropy_chain he hF hf hn
  have hh := halfMean_affine hn (fun _ hj => hg.affine_section he hF hf hn ha hj)
  exact hh.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ hA) (mul_le_mul_of_nonneg_left h₂ hB))
    (mul_le_mul_of_nonneg_left hi hC)) le_rfl)

end FengWangKac.Boltzmann
