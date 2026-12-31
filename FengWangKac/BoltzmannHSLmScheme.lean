import FengWangKac.BoltzmannHSLmIndex
import FengWangKac.BoltzmannHSLkUniform
import FengWangKac.BoltzmannHSEkDualTime

/-! # Global regular approximations for every supercritical angular power -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Appendix.ClassicalUpgrade

structure Scheme (b : Angular) (γ : ℝ) (f : Velocity → ℝ) where
  base : FirstMoment b
  soft : VerySoft γ
  below : γ < -2
  extra : Angular
  first : FirstMoment extra
  coefficient : ℕ → ℝ
  small : Tendsto coefficient atTop (𝓝 0)
  range : ∀ n, coefficient n ∈ Ioc 0 1
  law : ℕ → Angular
  adds : ∀ n, Adds b extra (law n) (coefficient n)
  angular : ∀ n, ∃ β ν₀ l D, PowerAngles (law n) β ν₀ (π/2) l D ∧ ν₀ < 1
  gap : ∀ n, Fisher.SphereGap (unfolded (law n)) (constant γ n)
  path : ℕ → ℝ → Velocity → ℝ
  regular : ∀ n, Regular (law n) (exponent γ n) (path n)
  initial : ∀ n, path n 0 = f

/-- Even when the sphere criterion is an equality, slightly decreasing
the strength of the speed singularity buys enough room to add a
vanishing angular component with a stronger power. -/
theorem scheme_exists (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) : Nonempty (Scheme b γ f) := by
  have he : γ < -2 := by linarith only [hc,hb.exponent.1]
  have hs : -2 - γ < 1 := by linarith only [hγ.1]
  obtain ⟨ν₁,h₁,h₂⟩ := exists_between hs
  have hν : ν₀ < ν₁ := by linarith only [hc,h₁]
  obtain ⟨b₁,β₁,hp⟩ := raise_power hb (show ν₁ ∈ Ioo ν₀ 2 from
    ⟨hν,h₂.trans (by norm_num)⟩)
  let ε := size b b₁ γ Λ
  have hε (n) : ε n ∈ Ioc 0 1 := size_range b b₁ he hd n
  let B (n) := augment b b₁ (hε n).1.le
  have hB (n) : Adds b b₁ (B n) (ε n) := augment_adds b b₁ _
  have hpow (n) := (hB n).power hb hp hν.le (hε n).1
  have hgap (n) := (hB n).unfolded_gap hg (constant_positive he n)
    (constant_slack he hd n) (hε n).1.le (min_le_right _ _)
  have hr (n) : -2 < exponent γ n + ν₁ := by linarith only [(exponent_range he n).1,h₁]
  choose u hu using fun n => subcritical hf (hpow n) (exponent_soft hγ he n)
    (hgap n) (by unfold constant; linarith) (hr n)
  exact ⟨⟨firstMoment hb (hν.trans h₂),hγ,he,b₁,firstMoment hp h₂,ε,size_limit b b₁ he hd,
    hε,B,hB,fun n => ⟨_,_,_,_,hpow n,h₂⟩,hgap,u,
    fun n => (hu n).solution.regular,fun n => (hu n).initial⟩⟩

namespace Scheme

variable (S : Scheme b γ f)

include S in
theorem kinetic (n : ℕ) : VerySoft (exponent γ n) :=
  exponent_soft S.soft S.below n

theorem square (γ : ℝ) (n : ℕ) : exponent γ n ^ 2 ≤ 4 * constant γ n := by
  unfold constant
  linarith

theorem first_law (n : ℕ) : FirstMoment (S.law n) := by
  obtain ⟨_,_,_,_,hp,hν⟩ := S.angular n
  exact firstMoment hp hν

theorem slice (n : ℕ) (ht : 0 ≤ t) : ∃ c C a A L, LogSlice (S.path n t) c C a A L :=
  (S.regular n).slice ht

theorem positive (n : ℕ) (ht : 0 ≤ t) : PositiveDensity (S.path n t) :=
  (S.regular n).density ht

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
