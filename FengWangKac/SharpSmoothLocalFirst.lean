import FengWangKac.SharpSmoothTransferEstimate
import FengWangKac.SharpTailOriginal
import FengWangKac.SharpLocalReduction

/-! # Eliminating the smoothing radius -/

noncomputable section
open MeasureTheory Real Set
namespace FengWangKac.Sharp

variable {n : ℕ} {η A B C D : ℝ} {F P : Configuration n → ℝ} {f : Velocity → ℝ}

def firstConstant (B C D η : ℝ) := 100*D + B * (1 + 1/(4*η)) + C

theorem TransferEstimate.remove {hn : 1 ≤ n}
    (ht : TransferEstimate hn F P f (smoothingRadius n η) A B C)
    (hη : 0 < η) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : firstEntropy hn P (smooth (smoothingRadius n η) f) ≤ D / (n:ℝ)^2) :
    firstEntropy hn F f ≤ firstConstant B C D η / (n:ℝ)^2 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn'' := zero_lt_one.trans_le hn'
  have h₁ := mul_le_mul_of_nonneg_left (smoothingRadius_transfer_le hn hη) hB
  have h₂ : C / (n:ℝ)^3 ≤ C / (n:ℝ)^2 := div_le_div_of_nonneg_left hC
    (by positivity) (pow_le_pow_right₀ hn' (by decide))
  have h₃ : B * smoothingRadius n η ^ 4 * (1 + log n) ≤
      B * (1 + 1/(4*η)) / (n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [h₁]
  refine ht.transfer.trans ?_
  unfold firstConstant
  rw [add_div,add_div,mul_div_assoc 100]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) h₃) h₂

def SmoothFirstBound (u : ℝ → Velocity → ℝ) (T η D : ℝ) (n₀ : ℕ) : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n), n₀ ≤ n → ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P →
    P 0 =ᵐ[volume] tensorDensity (smooth (smoothingRadius n η) (u 0)) →
    ∀ t ∈ Icc 0 T,
      firstEntropy hn (P t) (smooth (smoothingRadius n η) (u t)) ≤ D / (n:ℝ)^2

def FirstBound (u : ℝ → Velocity → ℝ) (T K : ℝ) : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n), ∀ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F →
    F 0 =ᵐ[volume] tensorDensity (u 0) → ∀ t ∈ Icc 0 T,
      firstEntropy hn (F t) (u t) ≤ K / (n:ℝ)^2

theorem first_small {n₀ : ℕ} {p M : ℝ} (hn : 1 ≤ n) (hsmall : n < n₀)
    (hp : 1 < p) (hM : 0 ≤ M) (hf : PositiveDensity f) (h : TransferLaw F f)
    (hi : Integrable (powerDensity F (tensorDensity f) p))
    (hm : (∫ V, powerDensity F (tensorDensity f) p V) ≤ M) :
    firstEntropy hn F f ≤ ((n₀:ℝ)^2 * (M / (p - 1))) / (n:ℝ)^2 := by
  have he := entropy_of_power h.pair hp hi (M := M)
    (hm.trans (by linarith only [add_one_le_exp M]))
  have ha := (blockD_le_full h.exchangeable h.pair hf hn).trans he
  rw [blockD_eq hn] at ha
  refine ha.trans ?_
  have hd := sub_pos.mpr hp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le
    (by exact_mod_cast hsmall.le) _) (by positivity)

end FengWangKac.Sharp
