import FengWangKac.BoltzmannAppendixFormContinuity

/-! # Uniform absolute bounds for changing the order of the regularized integrals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem reserve_linear {a b u w : ℝ} (hx : |u| ≤ M * reserve v z₀)
    (hy : |w| ≤ L * reserve v z₀) :
    |a * u + b * w| ≤ (|a| * M + |b| * L) * reserve v z₀ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

def DominatedForm (v : Velocity) (P : ℝ → Spin → ℝ) : Prop :=
  ∃ B, ∀ θ, FoldAngle θ → ∀ x : Spin, 0 < x.1 → |P θ x| ≤ B * reserve v x

theorem second_dominated_form (hf : Datum f C s L) (hγ : VerySoft γ)
    (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    DominatedForm v (secondForm f γ K v ξ η) := by
  obtain ⟨M,hj⟩ := datum_jet hf
  refine ⟨|testWeight K⁻¹ (bend f v ξ η) f v| * (128*M^2) +
    |K⁻¹ / f v| * (27*(128*M^2)),fun θ hθ x hx => ?_⟩
  have h := scattering_decay hf.smooth hj hθ
  rw [second_at_node hf.smooth hf.density.pos _ _ _ _ _ _ hx]
  exact reserve_linear (h.reserve_value v x)
    (h.twice_bound (scattering_zero f θ) (scattering_flat hf.smooth θ) hγ v hx hξ hη)

theorem shifted_dominated_form (hf : Datum f C s L) (hγ : VerySoft γ)
    (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) :
    DominatedForm v (shiftedTest f γ K v ξ) := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h : RayDecay (baseline f) (64*M^2) := initial_projection.bound hf.smooth hj
  have h₁ (θ : ℝ) (hθ : FoldAngle θ) (x : Spin) (hx : 0 < x.1) :
      |gainFactor γ θ * shiftForm f γ K v ξ θ x| ≤ 2 *
        (|testWeight (2*slope f v ξ / K) (slope f v ξ) f v| * (128*M^2) +
        |2*slope f v ξ / K / f v| * (4*(128*M^2))) * reserve v x := by
    have hd := displaced_decay hf.smooth hj hθ
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le (hθ.gain_ge hγ)),mul_assoc,
      shift_at_node hf.smooth hf.density.pos _ _ _ _ _ hx]
    exact mul_le_mul (hθ.gain_le hγ) (reserve_linear (hd.reserve_value v x)
      (hd.moving_bound (displaced_zero f θ) hγ v hx hξ)) (abs_nonneg _) zero_le_two
  have h₂ (θ : ℝ) (hθ : FoldAngle θ) (x : Spin) :
      |(gainFactor γ θ - 1) * baseForm f K v ξ x| ≤
        (|testWeight (2*slope f v ξ / K) (slope f v ξ) f v| * (64*M^2) +
        |2*slope f v ξ / K / f v| * (64*M^2)) * reserve v x := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hθ.gain_ge hγ))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hθ.gain_le hγ])).trans ?_
    rw [base_at_node hf.smooth hf.density.pos]
    exact reserve_linear (h.reserve_value v x) (h.fixed_bound v x hξ)
  refine ⟨2 * (|testWeight (2*slope f v ξ / K) (slope f v ξ) f v| * (128*M^2) +
    |2*slope f v ξ / K / f v| * (4*(128*M^2))) +
    (|testWeight (2*slope f v ξ / K) (slope f v ξ) f v| * (64*M^2) +
    |2*slope f v ξ / K / f v| * (64*M^2)),fun θ hθ x hx => ?_⟩
  exact ((abs_add_le _ _).trans (add_le_add (h₁ θ hθ x hx) (h₂ θ hθ x))).trans_eq
    (add_mul _ _ _).symm

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
