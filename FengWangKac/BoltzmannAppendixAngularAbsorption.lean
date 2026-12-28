import FengWangKac.BoltzmannAppendixMultiplierEnergy

/-! # Trading a path integral against its local negative term at every regularization -/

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

/-- The allowed multipliers range from zero up to the supplied cap. -/
def Absorption (r cap B : ℝ) (H : ℝ → ℝ) : Prop :=
  ∃ U D : ℝ → ℝ, ContinuousOn U (Icc 0 r) ∧ ContinuousOn D (Icc 0 r) ∧
    (∀ s ∈ Ioc 0 r, H s ≤ B*s^2 + arcIntegral U s - D s) ∧
    ∀ s ∈ Ioc 0 r, ∀ a ∈ Icc 0 cap, a * U s ≤ D s + B*a^2

def absorptionCost (b : Angular) (ν θ l D : ℝ) :=
  (π/2)^2*b.betaTwo + multiplierEnergy ν θ l D

theorem absorptionCost_nonneg (hb : PowerAngles b β ν₀ θ l D') :
    0 ≤ absorptionCost b ν₀ θ l D' :=
  add_nonneg (mul_nonneg (sq_nonneg _) b.second_pos.le) (multiplierEnergy_nonneg hb)

theorem path_integral (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hr' : r ≤ 1) (hB : 0 ≤ B)
    (hi : IntegrableOn H (Ioc 0 r))
    (hj : IntegrableOn J (Ioc 0 r) (regularAngles b ν₀ θ ε))
    (hp : ∀ s ∈ Ioc 0 r, ∀ a ∈ Icc 0 (multiplierPrice ν₀ l D' * r), a*H s ≤ J s + B*a^2) :
    (∫ s in Ioc 0 r, arcIntegral H s ∂regularAngles b ν₀ θ ε) ≤
      (∫ s in Ioc 0 r, J s ∂regularAngles b ν₀ θ ε) + B * multiplierEnergy ν₀ θ l D' := by
  letI := hb.finite he
  obtain ⟨_,hu,hu'⟩ := angular_triangle (regularAngles b ν₀ θ ε) r hi
  have hv := (multiplier_energy hb he hr hr').scale hB
  obtain ⟨hk,hk'⟩ := weighted_section hb he hr (hj.add hv.integrable)
  rw [hu']
  refine (integral_mono_ae hu hk ?_).trans (hk'.le.trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht := hp s hs _ (multiplier_small hb he hr hs)
    have hd := hb.density_pos he (Ioc_subset_Ioc_right hr hs)
    rw [weightedTail,tail_section hb he hr hs]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hd.le)
    rw [← mul_assoc,tailMultiplier,mul_div_cancel₀ _ hd.ne']
  simp only [Pi.add_apply]
  rw [integral_add hj hv.integrable]
  exact add_le_add le_rfl hv.le

theorem absorb (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hr' : r ≤ 1) (hB : 0 ≤ B)
    (hi : IntegrableOn H (Ioc 0 r) (regularAngles b ν₀ θ ε))
    (h : Absorption r (multiplierPrice ν₀ l D' * r) B H) :
    (∫ s in Ioc 0 r, H s ∂regularAngles b ν₀ θ ε) ≤ B * absorptionCost b ν₀ θ l D' := by
  obtain ⟨U,D,hU,hD,hp,hq⟩ := h
  letI := hb.finite he
  have hu : IntegrableOn U (Ioc 0 r) :=
    (hU.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hd : IntegrableOn D (Ioc 0 r) (regularAngles b ν₀ θ ε) :=
    (hD.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hx := (angular_triangle (regularAngles b ν₀ θ ε) r hu).1
  have hw := path_integral hb he hr hr' hB hu hd hq
  have hy := (angle_second hb.folded hb.exponent.1 he θ).scale hB
  have hz := (setIntegral_le_integral hy.integrable
    (ae_of_all _ fun s => mul_nonneg hB (sq_nonneg s)) (s := Ioc 0 r)).trans hy.le
  refine (integral_mono_ae hi ((hy.integrable.integrableOn.add hx).sub hd)
    ((ae_restrict_mem measurableSet_Ioc).mono hp)).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (hy.integrable.integrableOn.add hx) hd]
  simp only [Pi.add_apply]
  rw [integral_add hy.integrable.integrableOn hx]
  unfold absorptionCost
  rw [mul_add]
  linarith only [hz,hw]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
