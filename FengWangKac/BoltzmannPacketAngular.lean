import FengWangKac.BoltzmannPacketHit

/-! # The angular measure for arbitrary axes, including infinite total mass -/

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

def rays (b : Angular) (e : Direction) := surface.withDensity (fun σ => ENNReal.ofReal (b (dot e σ)))

instance rays_sigmaFinite (b : Angular) (e : Direction) : SigmaFinite (rays b e) := by
  unfold rays
  infer_instance

theorem rays_apply (b : Angular) (e : Direction) (hS : MeasurableSet S₁) :
    rays b e S₁ = ∫⁻ σ in S₁, ENNReal.ofReal (b (dot e σ)) ∂surface :=
  withDensity_apply _ hS

theorem rays_real (b : Angular) (e : Direction) (hS : MeasurableSet S₁) :
    (rays b e).real S₁ = ∫ σ in S₁, b (dot e σ) ∂surface := by
  rw [Measure.real,rays_apply _ _ hS]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => b.nonneg _))
    (b.measurable.comp (measurable_dot e)).aestronglyMeasurable).symm

theorem rays_marginal (b : Angular) (e : Direction) (hS : MeasurableSet U₁) :
    rays b e (directions e U₁) = angleMeasure b U₁ := by
  have hh := angleMeasure_lintegral b (F := U₁.indicator (fun _ => 1))
    (measurable_const.indicator hS)
  rw [lintegral_indicator hS,setLIntegral_const,one_mul] at hh
  rw [rays_apply _ _ (directions_meas e hS),← lintegral_indicator (directions_meas e hS),hh]
  refine Eq.trans ?_ (angular_lintegral (fun c => ENNReal.ofReal (b c) *
    U₁.indicator (fun _ => 1) (arccos c)) e pole)
  apply lintegral_congr
  intro σ
  by_cases h : arccos (dot e σ) ∈ U₁ <;> simp [directions,h]

theorem rays_power (hb : PowerAngles b β ν₀ θ l D) (e : Direction)
    (hS : MeasurableSet U₁) (hs : U₁ ⊆ Ioc 0 θ) :
    rays b e (directions e U₁) = ∫⁻ s in U₁, ENNReal.ofReal (β s) := by
  have he : (angleMeasure b).restrict (Ioc 0 θ) U₁ = angleMeasure b U₁ := by
    rw [Measure.restrict_apply hS,inter_eq_self_of_subset_left hs]
  rw [rays_marginal _ _ hS,← he,hb.marginal,
    withDensity_apply _ hS,Measure.restrict_restrict_of_subset hs]

end Packets

end FengWangKac.Boltzmann
