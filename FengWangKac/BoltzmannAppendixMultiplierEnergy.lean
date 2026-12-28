import FengWangKac.BoltzmannAppendixTailTransfer

/-! # Uniform square integrability of the angular multiplier at every cutoff scale -/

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

def multiplierEnergy (ν θ l D : ℝ) :=
  multiplierPrice ν l D ^ 2 * grazingCost ν θ D

theorem multiplierEnergy_nonneg (hb : PowerAngles b β ν₀ θ l D') :
    0 ≤ multiplierEnergy ν₀ θ l D' :=
  mul_nonneg (sq_nonneg _) (grazingCost_nonneg _ _ hb.upper_pos.le)

theorem multiplier_power (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hr' : r ≤ 1) (hs : s ∈ Ioc 0 r) :
    grazingDensity β ν₀ θ ε s * tailMultiplier β ν₀ θ ε r s ^ 2 ≤
      multiplierPrice ν₀ l D' ^ 2 * (D' * (s + min ε 1)^(1-ν₀)) := by
  have hd := Ioc_subset_Ioc_right hr hs
  have hp := add_pos hs.1 (lt_min he zero_lt_one)
  have ha := multiplier_bound hb he hr hs
  have hi : min r (s+ε) ≤ s + min ε 1 := by
    rw [← min_add_add_left]
    exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by linarith [hs.1]))
  have hj := mul_le_mul_of_nonneg_left hi (multiplier_positive hb).le
  have hk : (s+ε)^(-1-ν₀) ≤ (s + min ε 1)^(-1-ν₀) :=
    Real.rpow_le_rpow_of_nonpos hp (add_le_add le_rfl (min_le_left _ _)) (by linarith [hb.exponent.1])
  have hu := (hb.density_bounds he hd).2.trans (mul_le_mul_of_nonneg_left hk hb.upper_pos.le)
  rw [mul_comm]
  refine (mul_le_mul (pow_le_pow_left₀ ha.1 (ha.2.trans hj) 2) hu
    (hb.density_pos he hd).le (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,mul_assoc,mul_left_comm ((s + min ε 1)^2),← Real.rpow_two (s + min ε 1),
    ← Real.rpow_add hp,show 2+(-1-ν₀) = 1-ν₀ by ring]

theorem multiplier_energy (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hr' : r ≤ 1) :
    Expected ((regularAngles b ν₀ θ ε).restrict (Ioc 0 r))
      (fun s => tailMultiplier β ν₀ θ ε r s ^ 2) (multiplierEnergy ν₀ θ l D') := by
  letI := hb.finite he
  have hi : IntegrableOn (fun s => tailMultiplier β ν₀ θ ε r s ^ 2)
      (Ioc 0 r) (regularAngles b ν₀ θ ε) := by
    refine Integrable.of_bound ((multiplier_measurable hb ε r).pow_const 2).aestronglyMeasurable
      ((multiplierPrice ν₀ l D' * r)^2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hh := multiplier_small hb he hr hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hh.1 hh.2 _
  obtain ⟨hj,heq⟩ := weighted_section hb he hr hi
  have hk : min ε 1 ∈ Ioc (0:ℝ) 1 := ⟨lt_min he zero_lt_one,min_le_right _ _⟩
  have hx := ((translated_grazing_power hb.exponent.2 hb.angle.1 hk).scale
    hb.upper_pos.le).scale (sq_nonneg (multiplierPrice ν₀ l D'))
  have hm : Ioc (0:ℝ) r ⊆ Ioc 0 θ := Ioc_subset_Ioc_right hr
  have hn : IntegrableOn (fun s => multiplierPrice ν₀ l D'^2 * (D' * (s+min ε 1)^(1-ν₀)))
      (Ioc 0 θ) := hx.integrable
  refine ⟨hi,?_⟩
  rw [← heq]
  refine (integral_mono_ae hj (hn.mono_set hm)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => multiplier_power hb he hr hr' hs)).trans ?_
  refine (setIntegral_mono_set hn ?_ (Eventually.of_forall hm)).trans hx.le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hp := add_pos hs.1 hk.1
  exact mul_nonneg (sq_nonneg _) (mul_nonneg hb.upper_pos.le (Real.rpow_nonneg hp.le _))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
