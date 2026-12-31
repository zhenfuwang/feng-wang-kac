import FengWangKac.BoltzmannHSUfDyadic

/-! # Quantitative recovery of a derivative from superlinear second differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

theorem step_algebra (f : Velocity → ℝ) (ξ v : Velocity) (p : ℝ) :
    diff ξ p f v - diff ξ (p/2) f v =
      inc ((p/2) • ξ) (inc ((p/2) • ξ) f) v / p := by
  have he : v + (p/2) • ξ + (p/2) • ξ = v + p • ξ := by
    rw [add_assoc,← add_smul,add_halves]
  simp only [diff,inc,he]
  ring

theorem Gain.halve (hg : Gain 2 (1+σ) B f) (hξ : ‖ξ‖ ≤ 1)
    (hh : h ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    |diff ξ h f v - diff ξ (h/2) f v| ≤ B*h^σ := by
  have hi := (displacement hξ (half_pos hh.1).le).trans (half_le_self hh.1.le)
  rw [step_algebra,abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1]
  exact (hg.two hh hi hi v).trans_eq (by rw [Real.rpow_add hh.1,Real.rpow_one]; ring)

theorem Gain.error (hg : Gain 2 (1+σ) B f) (hf : ContDiff ℝ 1 f)
    (hσ : 0 < σ) (hξ : ‖ξ‖ ≤ 1) (hh : h ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    |diff ξ h f v - along ξ f v| ≤ series B σ*h^σ :=
  recover (H := fun p => diff ξ p f v) hh hσ (diff_limit hf ξ v) (fun _ hp => hg.halve hξ hp v)

theorem Gain.shift (hg : Gain 2 (1+σ) B f) (hf : ContDiff ℝ 1 f)
    (hσ : 0 < σ) (hξ : ‖ξ‖ ≤ 1) : Shift 0 σ (B+2*series B σ) (along ξ f) := by
  apply shift_unweighted
  intro h x hh hx v
  have hi : |diff ξ h f (v+x)-diff ξ h f v| ≤ B*h^σ := by
    rw [diff,diff,← sub_div,abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1]
    exact (hg.two hh hx (displacement hξ hh.1.le) v).trans_eq
      (by rw [Real.rpow_add hh.1,Real.rpow_one]; ring)
  have hj (w) := abs_le.mp (hg.error hf hσ hξ hh w)
  rw [inc,abs_le]
  constructor <;> linarith only [hj v,hj (v+x),abs_le.mp hi]

def derivativePrice (j : ℕ) (M B σ : ℝ) := series B σ + (2^j+1)*M

theorem Gain.derivative_size (hg : Gain 2 (1+σ) B f)
    (hs : Size (n+k) M f) (hf : ContDiff ℝ 1 f)
    (hB : 0 ≤ B) (hσ : 0 < σ) (hξ : ‖ξ‖ ≤ 1) (hk : (k:ℝ) ≤ n*σ) :
    Size k (derivativePrice (n+k) M B σ) (along ξ f) := by
  intro v
  let h := tail n v
  have hh : h ∈ Ioc (0:ℝ) 1 := ⟨tail_pos _ _,tail_one _ _⟩
  have hi : h^σ ≤ tail k v := by
    unfold h tail
    rw [Real.inv_rpow (pow_nonneg (bracket_pos v).le n),← Real.rpow_natCast_mul (bracket_pos v).le,
      ← Real.rpow_natCast]
    exact inv_anti₀ (Real.rpow_pos_of_pos (bracket_pos _) _)
      (Real.rpow_le_rpow_of_exponent_le (bracket_ge_one _) hk)
  have he : |diff ξ h f v| ≤ (2^(n+k)+1)*M*tail k v := by
    rw [diff,abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1]
    exact (hs.inc ((displacement hξ hh.1.le).trans hh.2) v).trans_eq
      (by rw [tail_prod]; unfold h; ring)
  have hj := (hg.error hf hσ hξ hh v).trans
    (mul_le_mul_of_nonneg_left hi (series_nonneg hB hσ))
  rw [derivativePrice,add_mul,abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hj]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
