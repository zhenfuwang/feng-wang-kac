import FengWangKac.SharpLocalNested
import FengWangKac.NormalizedMarginal

/-!
# Entropies of the first k labels

Use unnormalized entropy and include the empty block, whose entropy is
zero. Values beyond the particle count play no role in the estimates.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N k : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}

def blockD (F : Configuration N → ℝ) (f : Velocity → ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ N then totalEntropy (marginalDensity hk F) (tensorDensity f) else 0

theorem blockD_eq (hk : k ≤ N) :
    blockD F f k = totalEntropy (marginalDensity hk F) (tensorDensity f) :=
  dif_pos hk

theorem blockD_zero (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f) :
    blockD F f 0 = 0 := by
  let G := marginalDensity (Nat.zero_le N) F
  have hp := hF.marginal hf (Nat.zero_le N)
  have hu (x : Configuration 0) : tensorDensity f x = 1 := by simp [tensorDensity]
  have he (x : Configuration 0) : G x = tensorDensity f x := by
    have h : (fun y : Configuration 0 => G x * tensorDensity f y) = G := by
      funext y
      rw [hu,mul_one,Subsingleton.elim x y]
    have hi := congrArg (fun g : Configuration 0 → ℝ => ∫ y, g y) h
    change (∫ y, G x * tensorDensity f y) = ∫ y, marginalDensity (Nat.zero_le N) F y at hi
    rw [integral_const_mul,hp.reference_mass,hp.mass,mul_one] at hi
    exact hi.trans (hu x).symm
  rw [blockD_eq (Nat.zero_le N)]
  change totalEntropy G _ = 0
  rw [funext he]
  simp [totalEntropy,entropyDensity]

theorem blockD_nonneg (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hk : k ≤ N) : 0 ≤ blockD F f k := by
  rw [blockD_eq hk]
  exact (hF.marginal hf hk).totalEntropy_nonneg

theorem blockD_le_full (h : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hf : PositiveDensity f) (hk : k ≤ N) :
    blockD F f k ≤ totalEntropy F (tensorDensity f) := by
  rcases k.eq_zero_or_pos with rfl|hk'
  · rw [blockD_zero hF hf]
    exact hF.totalEntropy_nonneg
  rw [blockD_eq hk]
  have hn : 0 < (N : ℝ) := by exact_mod_cast hk'.trans_le hk
  apply (mul_le_mul_iff_right₀ hn).mp
  exact (h.block_entropy hF hf hk' hk).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hF.totalEntropy_nonneg)

end FengWangKac.Sharp
