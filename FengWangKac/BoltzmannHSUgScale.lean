import FengWangKac.BoltzmannHSUgTaylor

/-! # Scalar homogeneity and quantitative continuity of the bilinear collision map -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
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

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {W : Rate}

theorem scale_left (W : Rate) (a : ℝ) (f g : Velocity → ℝ) :
    collision W (a • f) g = a • collision W f g := by
  have hh (p : Pair) (σ : Direction) : flux W (a • f) g p σ = a * flux W f g p σ := by
    simp only [flux,mirrorSum,product,Pi.smul_apply,smul_eq_mul]
    ring
  have hp (p : Pair) : Decay.paired W (a • f) g p = a * Decay.paired W f g p := by
    unfold Decay.paired
    simp_rw [hh]
    rw [integral_const_mul]
    ring
  funext v
  simp only [collision,hp,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem scale_right (W : Rate) (a : ℝ) (f g : Velocity → ℝ) :
    collision W f (a • g) = a • collision W f g := by
  have hh (p : Pair) (σ : Direction) : flux W f (a • g) p σ = a * flux W f g p σ := by
    simp only [flux,mirrorSum,product,Pi.smul_apply,smul_eq_mul]
    ring
  have hp (p : Pair) : Decay.paired W f (a • g) p = a * Decay.paired W f g p := by
    unfold Decay.paired
    simp_rw [hh]
    rw [integral_const_mul]
    ring
  funext v
  simp only [collision,hp,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem Shape.gap_bound (hf : Shape 8 2 L₁ f₁) (hf' : Shape 8 2 L₂ f₂)
    (hg : Shape 8 2 M₁ g₁) (hg' : Shape 8 2 M₂ g₂)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hu : Shape 8 2 A (f₁-f₂)) (hv : Shape 8 2 B (g₁-g₂)) (v : Velocity) :
    |collision (full b γ) f₁ g₁ v - collision (full b γ) f₂ g₂ v| ≤
      (A*M₁+L₂*B)*Decay.price 4 b γ := by
  have hi := hf.gap hf' hg hg' hb hγ (k := 4) (by decide) hu hv
  have hj := (hu.bilinear_size hg hb hγ (k := 4) (d := 0) (by decide)).bound v
  have hk := (hf'.bilinear_size hv hb hγ (k := 4) (d := 0) (by decide)).bound v
  rw [← Pi.sub_apply,hi,Pi.add_apply]
  exact (abs_sum hj hk).trans_eq (by simp only [fee,pow_zero,mul_one]; ring)

theorem Shape.trivial_gap (h : Shape k d M f) : Shape k d 0 (f-f) := by
  simpa only [sub_self,abs_zero,zero_mul,zero_smul] using h.scale 0

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
