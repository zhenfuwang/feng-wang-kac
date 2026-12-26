import FengWangKac.SharpSmoothLocalRadius

/-!
# Optimal marginal scales from the static inequality and the first label

Relative entropy is unnormalized. The bound holds at every time in
the interval, including time zero, and hence also for its supremum.
-/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp

variable {n k : ℕ} {p M C K : ℝ} {F : Configuration n → ℝ} {f : Velocity → ℝ}

structure LocalRate (K : ℝ) (F : Configuration n → ℝ) (f : Velocity → ℝ) : Prop where
  pair : ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    EntropyPair (marginalDensity hkn F) (tensorDensity f)
  entropy : ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    totalEntropy (marginalDensity hkn F) (tensorDensity f) ≤ K * ((k:ℝ)/n)^2
  distance : ∀ {k : ℕ}, 0 < k → ∀ hkn : k ≤ n,
    (∫ x, |marginalDensity hkn F x - tensorDensity f x|) ≤ √(2*K) * ((k:ℝ)/n)

theorem local_pinsker {P G : Configuration k → ℝ} (h : EntropyPair P G)
    (hk : 0 < k) (he : totalEntropy P G ≤ K * ((k:ℝ)/n)^2) :
    (∫ x, |P x - G x|) ≤ √(2*K) * ((k:ℝ)/n) := by
  refine (h.pinsker hk).trans ((Real.sqrt_le_sqrt (y := 2 * (K * ((k:ℝ)/n)^2)) ?_).trans_eq ?_)
  · rw [mul_assoc,← totalEntropy_eq hk]
    exact mul_le_mul_of_nonneg_left he zero_le_two
  rw [← mul_assoc,Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (by positivity)]

theorem local_rate (hn : 1 ≤ n) (hp : 1 < p) (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : PositiveDensity f) (h : TransferLaw F f)
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hm : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M)
    (hpair : PairBound f p C) (h₁ : firstEntropy hn F f ≤ K / (n:ℝ)^2) :
    LocalRate (K + localConstant p C M) F f := by
  have hd := sub_pos.mpr hp
  have hL : 0 ≤ localConstant p C M := by unfold localConstant; positivity
  have hb {k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
      totalEntropy (marginalDensity hkn F) (tensorDensity f) ≤
        (K + localConstant p C M) * ((k:ℝ)/n)^2 := by
    have hu := (local_of_pair h.exchangeable h.pair hf hp hC hM hi hm hpair hk hkn).2
    rw [blockD_eq hn,blockD_eq hkn] at hu
    have hx := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) k)
    unfold firstEntropy at hx
    have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    have hy := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith) hK
    refine ((sub_le_iff_le_add.mp hu).trans (add_le_add_left hx _)).trans ?_
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [hy,show 0 ≤ localConstant p C M * k by positivity]
  exact ⟨fun _ hkn => h.pair.marginal hf hkn,fun hk hkn => hb hk hkn,
    fun hk hkn => local_pinsker (h.pair.marginal hf hkn) hk (hb hk hkn)⟩

end FengWangKac.Sharp
