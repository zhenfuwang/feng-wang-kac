import FengWangKac.BoltzmannPacketLineSites

/-! # Existence and decay of the full sequence of packet centers -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

def ringSites (R : ℝ) := ENNReal.ofReal (siteWeight R) • lineSites R

def tailSites := Measure.sum (fun j => ringSites (scale j))

theorem ringSites_charge (hR : 0 < R) : Integrable charge (ringSites R) ∧
    (∫ a, charge a ∂ringSites R) = siteWeight R * (2 * exp (R^2/2)) := by
  obtain ⟨hi,he⟩ := lineSites_charge hR
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [ringSites,integral_smul_measure,ENNReal.toReal_ofReal (siteWeight_pos hR).le,he,smul_eq_mul]

theorem tailSites_charge : Integrable charge tailSites := by
  refine ⟨(show Continuous charge by unfold charge; fun_prop).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => (zero_le_one.trans (charge_one a)))).mpr ?_⟩
  rw [tailSites,lintegral_sum_measure]
  have he (j : ℕ) : (∫⁻ a, ENNReal.ofReal (charge a) ∂ringSites (scale j)) =
      ENNReal.ofReal (siteWeight (scale j)*(2*exp (scale j^2/2))) := by
    obtain ⟨hi,he⟩ := ringSites_charge (scale_pos j)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun a => zero_le_one.trans
      (charge_one a)),he]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (siteWeight_pos (scale_pos j)).le (by positivity)) weighted_sum]
  exact ENNReal.ofReal_lt_top

theorem tail_sites : Sites tailSites := by
  refine ⟨(integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp ?_,
    Measure.ae_sum_iff.mpr (fun j => Measure.ae_smul_measure
      ((lineSites_support (scale_pos j)).mono fun _ ha => ha.1) _),tailSites_charge⟩
  exact tailSites_charge.mono' aestronglyMeasurable_const (ae_of_all _ fun a => by
    rw [norm_one]; exact charge_one a)

def tails (B : ℝ) := blend B tailSites

theorem tails_smooth (hB : 1 ≤ B) : ContDiff ℝ ∞ (tails B) :=
  (regular_shape B).superpose_smooth hB tail_sites

theorem tails_nonneg (B : ℝ) (v : Velocity) : 0 ≤ tails B v :=
  integral_nonneg fun _ => (exp_pos _).le

end Packets

end FengWangKac.Boltzmann
